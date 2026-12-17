import OmShortGreedy
import OmShortDecode

/- Quantifier levels are reused between all stages of the grid search.
   The synthesized program consumes an ordinary response function. -/
namespace Om
open Finset ListSearch SatGrid
noncomputable section
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 1400
set_option linter.unusedSectionVars false
variable {n b : ℕ} {G I : Type} [Field G] [Fintype G] [Fintype I] [DecidableEq I] [CountCode I]
local instance geqShort : DecidableEq (Cell G) := Classical.typeDecidableEq _
variable (φ : Word n → Bool) (a : ℕ)
  (D : Trail G → I → Short b 4 (Record (Cell G) n))

def candPlan (t : Trail G) : Short b 7 Bool :=
  .up (.up (quantify fun i => after (D t i) fun R =>
    decide (∃ u : Cell G, φ (R.2 u) = true)))

def choosePlan (t : Trail G) : Short b 7 (Finset (Cell G)) :=
  groupPlan a (fun i => after (D t i) Prod.fst) (used t) (n^2) fun i =>
    after (D t i) fun R => decide (Fintype.card G ^ 2 ≤ 2*n*R.1.card)

def gridPlan : ℕ → Trail G → Short b 7 Bool
  | 0,t => candPlan φ D t
  | k+1,t => .seq (candPlan φ D t) fun ok =>
    if ok then .ret true else .seq (choosePlan a D t) fun u => gridPlan k (u::t)

variable (d : Trail G → I → Record (Cell G) n)

theorem candidate_eq {S : Dispatch b} (h : correctTo S 7) (hi : Fintype.card I ≤ 2^b)
    (hd : ∀ t i, interp S (D t i) = d t i) (t : Trail G) :
    interp S (candPlan φ D t) = singletonTest G φ (d t) := by
  rw [candPlan,interp,interp]
  apply Bool.eq_iff_iff.mpr
  rw [quantify_iff (below (below h)) _ hi,singletonTest,decide_eq_true_eq]
  simp only [interp_after,hd,decide_eq_true_eq]

theorem choose_eq {S : Dispatch b} (h : correctTo S 7)
    (hr : roomFor a b) (hi : Fintype.card I ≤ 2^b)
    (hd : ∀ t i, interp S (D t i) = d t i) (t : Trail G) :
    interp S (choosePlan a D t) = freshGroup a d t := by
  rw [choosePlan,freshGroup,stageGroup]
  change _ = greedyA (fun i => (d t i).1) (implicitEst a (fun i => (d t i).1) (used t)) (retained G (d t)) (n^2)
  refine groupPlan_eq a _ (used t) h hr hi (fun i => (d t i).1) ?_ _ _ _ ?_
  · intro i
    rw [interp_after,hd]
  · intro i
    rw [interp_after,hd]
    simp [retained]

theorem grid_eq {S : Dispatch b} (h : correctTo S 7)
    (hr : roomFor a b) (hi : Fintype.card I ≤ 2^b)
    (hd : ∀ t i, interp S (D t i) = d t i) (k : ℕ) (t : Trail G) :
    interp S (gridPlan φ a D k t) = search φ a d k t := by
  induction k generalizing t with
  | zero => rw [gridPlan,search,candidate_eq φ D d h hi hd]
  | succ k ih =>
    rw [gridPlan,search,interp,candidate_eq φ D d h hi hd]
    cases singletonTest G φ (d t) with
    | true => simp only [if_true,Bool.true_or,interp]
    | false =>
      rw [if_neg (by decide : false ≠ true),interp,choose_eq a D d h hr hi hd,ih,Bool.false_or]

abbrev ScaleIndex (l : ℕ) := Codes (arity l) (block l) (2^(16*l)) (Large l)

def program (l : ℕ) (f : Word (2^l) → Bool) (e : Responses l) : Short (guess l) 7 Bool :=
  gridPlan f (space l) (fun t (i : ScaleIndex l) =>
    after (decodeBlock (2^(16*l)) (block l) (guess l) (e t) i) (report (ordering l)))
    (Fintype.card (Small l)/(2*(2^l)^2)) []

theorem program_eq (l : ℕ) (hl : 512 ≤ l) (S : Dispatch (guess l)) (h : correctTo S 7)
    (f : Word (2^l) → Bool) (e : Responses l) :
    interp S (program l f e) = fromHistory l f e := by
  obtain ⟨_,_,_,_,_,_,hw,_,_,hi,_⟩ := numeric_budget l hl
  have hK : width (wires l) ≤ space l := by
    rw [wires,width_eq _ (by omega)]
    exact (length_caps l hl).2.2.2.2
  have hcap := short_guesses _ hl _ _ hK (le_refl (space l))
  rw [program,fromHistory]
  apply grid_eq _ _ _ _ h (enough_room l hl)
  · rw [code_size,large_size l hl]
    exact hi.trans (Nat.pow_le_pow_right (by decide) ((enough_room l hl) _ le_rfl).1)
  · intro t i
    have hc : Fintype.card (Large l) ^ block l * (2^(16*l))^block l ≤ 2^space l := by
      rw [large_size l hl]
      exact hw
    have hm : 0 < block l := by unfold block; positivity
    rw [interp_after,decode_eq _ _ (below (below (below h))) (enough_room l hl) hcap.2.1 hc hm]
    rfl

end
end Om
