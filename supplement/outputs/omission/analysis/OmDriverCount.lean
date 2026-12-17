import OmSource

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section
variable (K : SourceRun l) {X Y : Type} {d b : ℕ}

abbrev RowRule (l : ℕ) := (k : Degree l) → Aff k.val (space l) → Bits k.val → Bool

def silence (k : Degree l) (F : Draws k) (y : Bits k.val) (s : RowRule l) :=
  !decide (k.val+1 ≤ (univ.filter fun i => s k (F i) y = true).card)

theorem weight_silence (φ : Ver l) (e : Responses l) (r : Answers l)
    (p : Patch l) (k : Degree l) (F : Draws k) (y : Bits k.val) :
    panelValue φ e r (.bin p k F y) = silence k F y (fun j f z => r (.weight p j f z)) := by
  have aux (i : Fin (2*(k.val+1))) :
      usePort e r (outlet (.bin p k F y) (.inr (.inr (.inl (pushPick (k := k) i))))) =
        r (.weight p k (F i) y) := by
    rw [outlet,dif_pos (show (pushPick (k := k) i).val < 2*(k.val+1) from i.isLt)]; rfl
  simp only [panelValue,finishPanel,tooFew,silence,aux]

theorem outer_silence (φ : Ver l) (e : Responses l) (r : Answers l)
    (p : Focus l) (k : Degree l) (F : Draws k) (y : Bits k.val) :
    panelValue φ e r (.hole p k F y) =
      silence k F y (fun j f z => r (.inspect p.h (.hit p.spent p.u j f z))) := by
  have aux (i : Fin (2*(k.val+1))) :
      usePort e r (outlet (.hole p k F y) (.inr (.inr (.inl (pushPick (k := k) i))))) =
        r (.inspect p.h (.hit p.spent p.u k (F i) y)) := by
    rw [outlet,dif_pos (show (pushPick (k := k) i).val < 2*(k.val+1) from i.isLt)]; rfl
  simp only [panelValue,finishPanel,tooFew,silence,aux]

/- The two counters share the same three-instruction expansion. The
   middle question looks for a failed bin and must negate the threshold. -/
theorem driver_count [Fintype X] [CountCode X] [DecidableEq X]
    (p : X → Short (guess l) d Bool) (s : RowRule l)
    (lost : (k : Degree l) → Draws k → Ticket l (d+1))
    (family : Degree l → Ticket l (d+2))
    (bin : (k : Degree l) → Draws k → Bits k.val → Panel l (d+1))
    (bundle : (k : Degree l) → Draws k → Panel l (d+2))
    (hb : ∀ k f w, unfoldTicket K.alphabet w (lost k f) =
      orStop (guessRank (bitRank k.val) w) (bin k f))
    (hf : ∀ k w, unfoldTicket K.alphabet w (family k) =
      orStop (guessRank (tupleRank k.val (space l)) w) (bundle k))
    (he : ∀ k f y, panelValue K.φ K.table (K.issue) (bin k f y) = silence k f y s)
    (ht : ∀ k f, panelValue K.φ K.table (K.issue) (bundle k f) = !(K.issue (lost k f)))
    (hp : ∀ k f y, Evaluated K (quantify fun x =>
      after (p x) fun ok => ok && decide (f.apply (label (space l) x) = y)) (s k f y)) :
    Evaluated K (countBlock (label (space l)) p)
      ((numerator (space l) (fun k => K.issue (family k)) : ℝ)/2) := by
  have hr := enough_room l (enough K.hl)
  have part (k : Degree l) : Evaluated K (testBlock (label (space l)) p k.val) (K.issue (family k)) := by
    rw [testBlock]
    apply Evaluated.send (K := K) _ (tupleRank k.val (space l)) (tuple_fits hr (Nat.le_of_lt_succ k.isLt))
      _ (bundle k) (hf k)
    intro F
    rw [ht,forEvery]
    apply Evaluated.map
    apply Evaluated.send (K := K) _ (bitRank k.val)
      (Nat.pow_le_pow_right (by decide) (hr k.val (Nat.le_of_lt_succ k.isLt)).1)
      _ (bin k F) (hb k F)
    intro y
    rw [he]
    have hz := Evaluated.rows (K := K) (fun i => hp k (F i) y)
    exact Evaluated.map K (Evaluated.map K hz (fun outcomes =>
      decide (k.val+1 ≤ (univ.filter fun i => outcomes i = true).card))) Bool.not
  exact Evaluated.map K (Evaluated.rows (K := K) part) fun pass => (numerator (space l) pass : ℝ)/2

end
end Om
