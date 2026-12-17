import OmRadix

/- The only data carried by an inner question are an explicit history,
   the parameters below and its prefix. There are no continuation
   closures, functions of a guessed word or answer tables in a ticket. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

abbrev Board (l : ℕ) := Cell (Small l)
abbrev Past (l : ℕ) := {h : Trail (Small l) // Fits (2^l) (Fintype.card (Small l)) h}
abbrev Degree (l : ℕ) := Fin (space l + 1)
abbrev Draws {l : ℕ} (k : Degree l) := Fin (2*(k.val+1)) → Aff k.val (space l)
abbrev ScalePoint {l : ℕ} (U : Finset (Large l)) := Pt (2^(16*l)) (block l) U
abbrev Folder (l : ℕ) := Finset (Board l)
abbrev Sheet (l : ℕ) := Record (Board l) (2^l)

structure Patch (l : ℕ) where
  h : Past l
  c : Fin (arity l + 1)
  U : Finset (Large l)
  limit : U.card ≤ block l
  v : BWord U

def held (h : Past l) (i : ScaleIndex l) (u y : Large l) : Patch l where
  h := h
  c := i.1
  U := insert u (ptsSet i.2.1)
  limit := by
    apply (card_insert_le ..).trans
    have ht : (ptsSet i.2.1).card ≤ block l - 1 :=
      card_image_le.trans (by rw [card_univ,Fintype.card_fin])
    have hm : 0 < block l := by unfold block; positivity
    omega
  v := blockWord (ptsSet i.2.1) (ptsVal i.2.1) u y

structure Focus (l : ℕ) where
  h : Past l
  spent : Folder l
  u : Board l

inductive Purpose (l : ℕ)
  | candidate
  | alive (spent : Folder l)
  | hit (spent : Folder l) (u : Board l) (k : Degree l)
    (f : Aff k.val (space l)) (y : Bits k.val)

inductive Ticket (l : ℕ) : ℕ → Type
  | denied (p : Patch l) : Ticket l 0
  | weight (p : Patch l) (k : Degree l) (f : Aff k.val (space l)) (y : Bits k.val) : Ticket l 1
  | lost (p : Patch l) (k : Degree l) (f : Draws k) : Ticket l 2
  | tests (p : Patch l) (k : Degree l) : Ticket l 3
  | inspect (h : Past l) (why : Purpose l) : Ticket l 4
  | gap (p : Focus l) (k : Degree l) (f : Draws k) : Ticket l 5
  | family (p : Focus l) (k : Degree l) : Ticket l 6

theorem ticket_levels {d : ℕ} (p : Ticket l d) : d < 7 := by
  cases p <;> decide

abbrev Answers (l : ℕ) := {d : ℕ} → Ticket l d → Bool
abbrev Pick (l : ℕ) := Fin (2*(space l+1))
abbrev Socket (l : ℕ) :=
  Fin (width (wires l)) ⊕ Unit ⊕ Pick l ⊕ Large l × Large l × Option (Degree l)

def pushPick {k : Degree l} (i : Fin (2*(k.val+1))) : Pick l :=
  Fin.castLE (Nat.mul_le_mul_left _ iBound) i
  where iBound : k.val+1 ≤ space l+1 := k.isLt

def tooFew (k : Degree l) (row : Socket l → Bool) : Bool :=
  !decide (k.val+1 ≤ (univ.filter fun i : Fin (2*(k.val+1)) =>
    row (.inr (.inr (.inl (pushPick (k := k) i)))) = true).card)

def single (row : Socket l → Bool) := row (.inr (.inl ()))

def symbol (u y : Large l) (j : Option (Degree l)) : Socket l :=
  .inr (.inr (.inr (u,y,j)))

def scoreFrom (row : Socket l → Bool) (u y : Large l) : ℝ :=
  if !(row (symbol u y none)) then
    (numerator (space l) (fun k => row (symbol u y (some k))) : ℝ) / 2
  else 0

def gatherFrom (i : ScaleIndex l) (scores : Large l → Large l → ℝ) :=
  let T := ptsSet i.2.1
  let vals := ptsVal i.2.1
  T.image (fun t => (t,vals t)) ∪ (univ \ T).biUnion fun u =>
    (top (scores u) (fun y => (Fintype.equivFin (Large l) y : ℕ)) ((2^(16*l))^2)).image fun y => (u,y)

def sheetFrom (i : ScaleIndex l) (scores : Large l → Large l → ℝ) : Sheet l :=
  let P := gatherFrom i scores
  report (ordering l) (readout (((rootList (candidates P (2^(16*l)) (Fintype.card (Large l)/3))).get? i.2.2).getD 0))

def eligible (S : Sheet l) (spent : Folder l) : Bool :=
  decide (Fintype.card (Small l)^2 ≤ 2*(2^l)*S.1.card) && decide (Disjoint spent S.1)

def inspectResult (φ : Ver l) (h : Past l) (i : ScaleIndex l) (S : Sheet l) : Purpose l → Bool
  | .candidate => decide (∃ u : Board l, φ (S.2 u) = true)
  | .alive spent => eligible S spent
  | .hit spent u _ f y => (eligible S spent && decide (u ∈ S.1 \ used h.val)) &&
      decide (f.apply (label (space l) i) = y)

def weightResult (p : Patch l) (k : Degree l) (f : Aff k.val (space l)) (y : Bits k.val)
    (x : ScalePoint p.U) (ok : Bool) :=
  (ok && decide (x.2.val < (2^(16*l))^(Fintype.card (Blk p.U) - WeightedPredictor.dist p.v x.1))) &&
    decide (f.apply (label (space l) x) = y)

end
end Om
