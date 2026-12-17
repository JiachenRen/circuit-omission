import OmEmit
import OmCausal

/- With these choices the hash inputs are literally low input wires.
   Parsing is still necessary for membership and to reject unused ranks. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {a b l : ℕ}
noncomputable section

def digitBook (l : ℕ) : Alphabet l where
  field := Fintype.equivFin _
  order := fun U => (orderedSites (Fintype.equivFin (Large l)) U).trans
    (finCongr (Fintype.card_coe U).symm)

theorem read_digit (w : Word b) (i : Fin b) :
    (rankWord b w).val.testBit i.val = w i := by
  have h : (rankWord b w).val / 2^i.val % 2 = (finTwoEquiv.symm (w i)).val := by
    let x := fun j => finTwoEquiv.symm (w j)
    exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply x) i)
  rw [Nat.testBit_to_div_mod,h]
  cases w i <;> decide

def lowWires (h : a ≤ b) (w : Word b) : Bits a :=
  fun i => if w (Fin.castLE h i) then 1 else 0

theorem live_label {X : Type} [c : CountCode X] {N : ℕ} (u : X ≃ Fin N)
    (agree : ∀ x, (u x).val = (c.rank x).val)
    (h : a ≤ b) (w : Word b) {x : X} (hw : guessRank u w = some x) :
    label a x = lowWires h w := by
  have hv : (c.rank x).val = (rankWord b w).val := by
    rw [← agree x]
    unfold guessRank takeRank at hw
    split at hw
    · cases Option.some.inj hw
      rw [Equiv.apply_symm_apply]
    · contradiction
  funext i
  simp only [label,hv,lowWires]
  rw [show (rankWord b w).val.testBit i.val = w (Fin.castLE h i) from read_digit w (Fin.castLE h i)]

theorem site_cast {T F : Type} {k k' q N : ℕ} (e : k = k') (u : T ≃ Fin k)
    (f : F ≃ Fin q) (x : (T → F) × Fin N) :
    (wordPosition (u.trans (finCongr e)) f N x).val =
      (wordPosition u f N x).val := by
  cases e
  rfl

theorem weight_wires (hl : 512 ≤ l) (p : Patch l) (w : Word (guess l))
    {x : ScalePoint p.U} (hw : guessRank (pointCode (digitBook l) p) w = some x) :
    label (space l) x = lowWires ((enough_room l hl) _ le_rfl).1 w := by
  apply live_label _ _ _ _ hw
  intro z
  exact site_cast (Fintype.card_coe p.U).symm
    (orderedSites (Fintype.equivFin (Large l)) p.U) (Fintype.equivFin _) z

theorem index_wires (hl : 512 ≤ l) (w : Word (guess l))
    {x : ScaleIndex l} (hw : guessRank (bookCode (digitBook l)) w = some x) :
    label (space l) x = lowWires ((enough_room l hl) _ le_rfl).1 w :=
  live_label _ (fun _ => rfl) _ _ hw


theorem patch_fits (hl : 512 ≤ l) (p : Patch l) :
    coordinatesFit (Large l) p.U.card (space l) := by
  have h := (numeric_budget l hl).2.2.2.2.2.1
  apply binary_fit (U := p.U) (large_size l hl)
  rw [large_size l hl]
  exact (Nat.pow_le_pow_right (by positivity) p.limit).trans h

theorem weight_input (hl : 512 ≤ l) (p : Patch l) (k : Degree l)
    (f : Aff k.val (space l)) (y : Bits k.val) (w : Word (guess l))
    (φ : Ver l) (z : Row l) :
    finishPanel φ z (unfoldTicket (digitBook l) w (.weight p k f y)) =
      match guessRank (pointCode (digitBook l) p) w with
      | none => false
      | some x => ((!single z) && decide (x.2.val <
          (2^(16*l))^(Fintype.card (Blk p.U) - WeightedPredictor.dist p.v x.1))) &&
          decide (f.apply (lowWires ((enough_room l hl) _ le_rfl).1 w) = y) := by
  rw [unfoldTicket]
  cases hw : guessRank (pointCode (digitBook l) p) w with
  | none => rfl
  | some x =>
    change weightResult p k f y x (!single z) = _
    rw [weightResult,weight_wires hl p w hw]

theorem index_input (hl : 512 ≤ l) (h : Past l) (spent : Folder l) (u : Board l)
    (k : Degree l) (f : Aff k.val (space l)) (y : Bits k.val) (w : Word (guess l))
    (φ : Ver l) (z : Row l) :
    finishPanel φ z (unfoldTicket (digitBook l) w (.inspect h (.hit spent u k f y))) =
      match guessRank (bookCode (digitBook l)) w with
      | none => false
      | some i => (eligible (sheetFrom i (scoreFrom z)) spent &&
            decide (u ∈ (sheetFrom i (scoreFrom z)).1 \ used h.val)) &&
          decide (f.apply (lowWires ((enough_room l hl) _ le_rfl).1 w) = y) := by
  rw [unfoldTicket]
  cases hw : guessRank (bookCode (digitBook l)) w with
  | none => rfl
  | some i =>
    change ((eligible (sheetFrom i (scoreFrom z)) spent &&
      decide (u ∈ (sheetFrom i (scoreFrom z)).1 \ used h.val)) &&
      decide (f.apply (label (space l) i) = y)) = _
    rw [index_wires hl w hw]

/-- The circuit obtained by parsing the writer's actual output evaluates
    the requested test on every padded guess. No legality or agreement of
    answers is assumed here. Earlier interfaces are evaluated recursively. -/
theorem emitted_test {n d : ℕ} (J : TableInput n l) (x : Boundary n) (q : Ticket l d) :
    ∃ C : Net (2^resize l) 1,
      decodeNet (generate n l (List.ofFn (packQuery J.α (enough J.hl) x q))) =
        some (bundle C) ∧
      cost C ≤ chipBudget n l ∧
      ∀ w, ev J.a (adapter J (dispatchRaw J d) d) C w 0 =
        padShort l (bodyValue J.α (targetAt J x) (responsesAt J x) (dispatchRaw J 7 x) q) w := by
  refine ⟨verifierNet J.α (enough J.hl) x q,?_,(uniform_dimensions _ _ _ _).1,
    raw_substitution J x q⟩
  rw [generate_exact,decode_ok]

end
end Om
