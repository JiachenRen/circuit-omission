import OmShortCount

/- Predicate access to the exponentially large family of indices. A scan
   stores its chosen cells and tests the current index against those cells.
   There is no tabulation over indices. -/
namespace Om
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {b : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [CountCode I]
  [Fintype E] [DecidableEq E] [Nonempty E]
variable (a : ℕ) (P : I → Short b 4 (Finset E)) (H : Finset E)

def freshScore (Q : I → Short b 4 Bool) (u : E) : Short b 7 ℝ :=
  countBlock (label a) fun i => .seq (Q i) fun keep =>
    after (P i) fun V => keep && decide (u ∈ V \ H)

def groupPlan : ℕ → (I → Short b 4 Bool) → Short b 7 (Finset E)
  | 0,_ => .ret ∅
  | k+1,Q => .seq (.up (.up (quantify Q))) fun any =>
      if any then .seq (.tab (freshScore a P H Q)) fun f =>
        let u := winner f
        after (groupPlan k (fun i => .seq (Q i) fun keep =>
          after (P i) fun V => keep && decide (u ∉ V))) (insert u)
      else .ret ∅

def implicitEst (a : ℕ) (supp : I → Finset E) (H : Finset E) (R : Finset I) (u : E) :=
  estimate (label a) (R.filter fun i => u ∈ supp i \ H)

theorem freshScore_eq {S : Dispatch b} (h : correctTo S 7)
    (hr : roomFor a b) (hi : Fintype.card I ≤ 2^b)
    (supp : I → Finset E) (hp : ∀ i, interp S (P i) = supp i)
    (Q : I → Short b 4 Bool) (R : Finset I) (hq : ∀ i, interp S (Q i) = true ↔ i ∈ R) :
    interp S (.tab (freshScore a P H Q)) = implicitEst a supp H R := by
  rw [interp]
  funext u
  apply countBlock_eq _ _ h _ _ hi hr
  intro i
  rw [interp,interp_after,hp,Bool.and_eq_true,hq,decide_eq_true_eq,mem_filter]

theorem groupPlan_eq {S : Dispatch b} (h : correctTo S 7)
    (hr : roomFor a b) (hi : Fintype.card I ≤ 2^b)
    (supp : I → Finset E) (hp : ∀ i, interp S (P i) = supp i)
    (k : ℕ) (Q : I → Short b 4 Bool) (R : Finset I)
    (hq : ∀ i, interp S (Q i) = true ↔ i ∈ R) :
    interp S (groupPlan a P H k Q) = greedyA supp (implicitEst a supp H) R k := by
  induction k generalizing Q R with
  | zero => rw [groupPlan,interp,greedyA]
  | succ k ih =>
    rw [groupPlan,interp,interp,interp,greedyA]
    have he : interp S (quantify Q) = true ↔ R.Nonempty := by
      rw [quantify_iff (below (below h)) Q hi]
      simp only [hq,Finset.Nonempty]
    by_cases yes : R.Nonempty
    · rw [if_pos yes,if_pos (he.mpr yes),interp,freshScore_eq a P H h hr hi supp hp Q R hq,
        interp_after,pick]
      apply congrArg
      apply ih
      intro i
      rw [interp,interp_after,hp,Bool.and_eq_true,hq,decide_eq_true_eq,mem_filter]
    · rw [if_neg yes,if_neg (mt he.mp yes),interp]

end
end Om
