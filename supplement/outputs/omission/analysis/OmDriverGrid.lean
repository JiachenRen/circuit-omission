import OmDriverRecord

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- The evolving exclusion predicate is represented by the chosen cells.
   Even on bad tapes every use of the same ticket has the same value. -/
def freshScores (r : Answers l) (h : Past l) (spent : Folder l) (u : Board l) : ℝ :=
  (numerator (space l) (fun k => r (.family ⟨h,spent,u⟩ k)) : ℝ)/2

def sweep (r : Answers l) (h : Past l) : ℕ → Folder l → Folder l
  | 0,_ => ∅
  | k+1,spent =>
    if r (.inspect h (.alive spent)) then
      let u := winner (freshScores r h spent)
      insert u (sweep r h k (insert u spent))
    else ∅

theorem sweep_size (r : Answers l) (h : Past l) (k : ℕ) (spent : Folder l) :
    (sweep r h k spent).card ≤ k := by
  induction k generalizing spent with
  | zero => rw [sweep,card_empty]
  | succ k ih =>
    rw [sweep]
    split
    · exact (card_insert_le ..).trans (Nat.succ_le_succ (ih _))
    · simp

def traverseGrid (r : Answers l) : ℕ → Trail (Small l) → Bool
  | 0,h => if hf : Fits (2^l) (Fintype.card (Small l)) h then
      r (.inspect ⟨h,hf⟩ .candidate) else false
  | k+1,h => if hf : Fits (2^l) (Fintype.card (Small l)) h then
      if r (.inspect ⟨h,hf⟩ .candidate) then true
      else traverseGrid r k (sweep r ⟨h,hf⟩ ((2^l)^2) ∅ :: h)
    else false

def totalRounds (l : ℕ) := Fintype.card (Small l) / (2*(2^l)^2)

def ticketSearch (r : Answers l) := traverseGrid r (totalRounds l) []

theorem avoid_insert (S : Sheet l) (spent : Folder l) (u : Board l) :
    eligible S (insert u spent) = (eligible S spent && decide (u ∉ S.1)) := by
  apply Bool.eq_iff_iff.mpr
  simp [eligible,disjoint_insert_left]
  tauto

variable (K : SourceRun l) {X Y : Type} {d b : ℕ}

abbrev SupportPlan (h : Past l) (i : ScaleIndex l) :=
  after (observations l K.table h.val i) Prod.fst

def Keeps (h : Past l) (spent : Folder l) (Q : ScaleIndex l → Short (guess l) 4 Bool) :=
  ∀ i, Evaluated K (Q i) (eligible (reported (K.issue) h i) spent)

theorem persist_cells (h : Past l) (spent : Folder l)
    (Q : ScaleIndex l → Short (guess l) 4 Bool) (hq : Keeps K h spent Q) (u : Board l) :
    Keeps K h (insert u spent) (fun i => .seq (Q i) fun ok =>
      after (SupportPlan K h i) fun V => ok && decide (u ∉ V)) := by
  intro i
  rw [avoid_insert]
  apply Evaluated.next (K := K) (hq i)
  exact Evaluated.map K (Evaluated.map K (driver_sheet K h i) Prod.fst) _

theorem driver_fresh (h : Past l) (spent : Folder l)
    (Q : ScaleIndex l → Short (guess l) 4 Bool) (hq : Keeps K h spent Q) (u : Board l) :
    Evaluated K (freshScore (space l) (SupportPlan K h) (used h.val) Q u)
      (freshScores (K.issue) h spent u) := by
  let p : Focus l := ⟨h,spent,u⟩
  rw [freshScore]
  refine driver_count K _ (fun k f y => K.issue (.inspect h (.hit spent u k f y)))
    (.gap p) (.family p) (.hole p) (.group p) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (outer_silence _ _ _ p) (fun _ _ => rfl) ?_
  intro k f y
  apply driver_inspect K
  intro i
  rw [inspectResult]
  apply Evaluated.map
  apply Evaluated.next (K := K) (hq i)
  exact Evaluated.map K (Evaluated.map K (driver_sheet K h i) Prod.fst) _

theorem driver_greedy (h : Past l) (spent : Folder l)
    (Q : ScaleIndex l → Short (guess l) 4 Bool) (hq : Keeps K h spent Q) (k : ℕ) :
    Evaluated K (groupPlan (space l) (SupportPlan K h) (used h.val) k Q)
      (sweep (K.issue) h k spent) := by
  induction k generalizing spent Q with
  | zero => rw [groupPlan,sweep]; exact Evaluated.emit (K := K) _
  | succ k ih =>
    rw [groupPlan,sweep]
    have g := driver_inspect K h (.alive spent) Q hq
    apply Evaluated.next (K := K) (Evaluated.raise (K := K) (Evaluated.raise (K := K) g))
    split
    · apply Evaluated.next (K := K) (Evaluated.rows (K := K) (driver_fresh K h spent Q hq))
      exact Evaluated.map K (ih _ _ (persist_cells K h spent Q hq _)) _
    · exact Evaluated.emit (K := K) _

theorem driver_choose (h : Past l) :
    Evaluated K (choosePlan (space l) (observations l K.table) h.val)
      (sweep (K.issue) h ((2^l)^2) ∅) := by
  have he : geqShort (G := Small l) = (inferInstance : DecidableEq (Board l)) :=
    Subsingleton.elim _ _
  rw [choosePlan,he]
  apply driver_greedy K h ∅
  intro i
  have em (s : Folder l) : decide (Disjoint ∅ s) = true := decide_eq_true (by simp)
  simp only [eligible,em,Bool.and_true]
  exact Evaluated.map K (driver_sheet K h i) _

theorem driver_grid (k : ℕ) (h : Past l)
    (hh : h.val.length + k ≤ totalRounds l) :
    Evaluated K (gridPlan K.φ (space l) (observations l K.table) k h.val)
      (traverseGrid (K.issue) k h.val) := by
  induction k generalizing h with
  | zero =>
    rw [gridPlan,traverseGrid,dif_pos h.property]
    exact driver_candidate K h
  | succ k ih =>
    rw [gridPlan,traverseGrid,dif_pos h.property]
    apply Evaluated.next (K := K) (driver_candidate K h)
    split
    · exact Evaluated.emit (K := K) true
    · apply Evaluated.next (K := K) (driver_choose K h)
      let z := sweep (K.issue) h ((2^l)^2) ∅
      have fit : Fits (2^l) (Fintype.card (Small l)) (z :: h.val) := by
        refine ⟨?_,?_⟩
        · change (z :: h.val).length ≤ totalRounds l
          rw [List.length_cons]; omega
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|h'
          · exact sweep_size ..
          · exact h.property.2 u h'
      exact ih ⟨z :: h.val,fit⟩ (by
        change (z :: h.val).length + k ≤ totalRounds l
        rw [List.length_cons]; omega)

theorem driver_done :
    Evaluated K (program l K.φ K.table) (ticketSearch (K.issue)) :=
  driver_grid K (totalRounds l) ⟨[],by simp [Fits]⟩ (by simp)

end
end Om
