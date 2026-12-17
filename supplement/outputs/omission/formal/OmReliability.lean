import OmCompiler
import OmBlackBox
import OmRandom

/- The error sets at later levels may depend on the whole previous tape
   prefix. The bound is over all descriptions, including malformed inputs
   and off-promise queries where the bad set can just be empty. -/
namespace Om
open Finset
open scoped Classical
set_option maxHeartbeats 1100000
variable {R T : Type} [Fintype R] [DecidableEq R]

def fails (bad : List R → Finset R) (history : List R) :
    (d : ℕ) → (Fin d → R) → Prop
  | 0, _ => False
  | d+1, v => v 0 ∈ bad history ∨ fails bad (v 0 :: history) d (fun i => v i.succ)

theorem prefix_error (bad : List R → Finset R) (D d : ℕ)
    (h : ∀ hist, D * (bad hist).card ≤ Fintype.card R) (hist : List R) :
    D * (univ.filter (fails bad hist d)).card ≤ d * Fintype.card R ^ d := by
  induction d generalizing hist with
  | zero => simp [fails]
  | succ d ih =>
    let N := Fintype.card R
    let B := fun r : R => univ.filter (fun v : Fin d → R =>
      r ∈ bad hist ∨ fails bad (r :: hist) d v)
    have p (r : R) : D * (B r).card ≤ d*N^d +
        if r ∈ bad hist then D*N^d else 0 := by
      by_cases hr : r ∈ bad hist
      · rw [if_pos hr]
        apply le_add_left
        apply Nat.mul_le_mul_left
        apply (card_le_univ _).trans
        rw [Fintype.card_fun,Fintype.card_fin]
      · rw [if_neg hr,add_zero]
        apply le_trans _ (ih (r :: hist))
        apply Nat.mul_le_mul_left
        exact card_le_card (fun v hv =>
          mem_filter.mpr ⟨mem_univ v,((mem_filter.mp hv).2).resolve_left hr⟩)
    have eq : (univ.filter (fails bad hist (d+1))).card = ∑ r, (B r).card := by
      simp only [B,card_filter]
      rw [← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => R)), Fintype.sum_prod_type]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro t _
      simp [Fin.consEquiv,fails]
    rw [eq,mul_sum]
    apply (sum_le_sum (fun r _ => p r)).trans
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ]
    rw [show (univ.filter fun r => r ∈ bad hist) = bad hist by ext; simp]
    dsimp [N]
    rw [pow_succ]
    nlinarith only [Nat.mul_le_mul_right (Fintype.card R^d) (h hist)]

/-- Each stage costs 2^(-t-3) even conditional on all previous choices.
    There are at most 2^(V+1) binary descriptions of length at most V. -/
theorem eight_levels (t : ℕ) (V : List R → ℕ) (ds : List R → Finset T)
    (err : List R → T → Finset R)
    (size : ∀ p, (ds p).card ≤ 2^(V p+1))
    (reliable : ∀ p x, x ∈ ds p → 2^(V p+t+4) * (err p x).card ≤ Fintype.card R) :
    2^t * (univ.filter (fails (fun p => (ds p).biUnion (err p)) [] (Nesting.D 2))).card
      ≤ Fintype.card R ^ 8 := by
  have stage (p : List R) : 2^(t+3) * ((ds p).biUnion (err p)).card ≤ Fintype.card R := by
    apply union_good (ds p) (err p) (V p) (t+2) (size p)
    intro x hx
    rw [show V p + (t+2) + 2 = V p+t+4 by omega]
    exact reliable p x hx
  rw [Nesting.D_two]
  have h := prefix_error _ _ 8 stage []
  rw [pow_add,show (2:ℕ)^3 = 8 by decide,mul_comm (2^t),mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by decide)

end Om
