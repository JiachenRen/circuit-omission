import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Positivity

/- Independent repetitions: counting tuples with many coordinates in a small set. -/
namespace Om
open Finset

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Tuples of length `2M` with at least `M` coordinates in `B`. -/
def manyIn (B : Finset R) (M : ℕ) : Finset (Fin (2 * M) → R) :=
  univ.filter fun ρ => M ≤ (univ.filter fun i => ρ i ∈ B).card

/-- Exact counting form: with `b = |B| ≤ g = |R| - |B|`, at most `4^M (b g)^M` tuples. -/
theorem manyIn_card (B : Finset R) (M : ℕ) (hB : 2 * B.card ≤ Fintype.card R) :
    (manyIn B M).card ≤ 4 ^ M * (B.card * (Fintype.card R - B.card)) ^ M := by
  by_cases hz : B.card = 0
  · rw [card_eq_zero.mp hz]
    cases M <;> simp [manyIn]
  let b := B.card
  let g := Fintype.card R - b
  have hbg : b ≤ g := by dsimp [g,b]; omega
  have hb : 0 < b := Nat.pos_of_ne_zero hz
  let w (x : R) := if x ∈ B then g else b
  have sw : ∑ x, w x = 2 * (b*g) := by
    have he : (univ.filter fun x : R => x ∉ B).card = g := by
      rw [show (univ.filter fun x : R => x ∉ B) = univ \ B by ext; simp,
        card_sdiff (subset_univ _),card_univ]
    simp only [w,sum_ite,sum_const,smul_eq_mul,he]
    rw [show (univ.filter fun x => x ∈ B) = B by ext; simp]
    change b*g+g*b = _
    ring
  have ht : (manyIn B M).card * (b*g)^M ≤ (2*(b*g))^(2*M) := by
    rw [← sw,Fintype.sum_pow,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (manyIn B M)))
    apply sum_le_sum
    intro f hf
    have ha := (mem_filter.mp hf).2
    have hc := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => f i ∈ B)
    rw [card_univ,Fintype.card_fin] at hc
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ha
    have hd : M = t + (univ.filter fun i => f i ∉ B).card := by omega
    simp only [w,prod_ite,prod_const,ht,pow_add,mul_pow]
    rw [mul_comm (b^M),mul_assoc]
    apply Nat.mul_le_mul_left
    conv_lhs => rw [hd,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbg _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.mul_pos hb (hb.trans_le hbg)) M)
  change _ ≤ 4 ^ M * (b*g)^M * (b*g)^M
  apply ht.trans
  rw [pow_mul, mul_pow, show 2^2 = (4:ℕ) by decide, mul_pow, pow_two (b*g), mul_pow (b*g), ← mul_assoc]

/-- If `B` has density at most `1/64`, the fraction of such tuples is at most `16^{-M}`. -/
theorem manyIn_64 (B : Finset R) (M : ℕ) (hB : 64 * B.card ≤ Fintype.card R) :
    16 ^ M * (manyIn B M).card ≤ Fintype.card R ^ (2 * M) := by
  apply (Nat.mul_le_mul_left _ (manyIn_card B M (by omega))).trans
  rw [← mul_pow,← mul_pow, pow_mul]
  apply Nat.pow_le_pow_left
  have h := Nat.mul_le_mul hB (Nat.sub_le (Fintype.card R) B.card)
  nlinarith only [h]

/-- If `B` has density at most `1/3`, the fraction is at most `(8/9)^M`. -/
theorem manyIn_3 (B : Finset R) (M : ℕ) (hB : 3 * B.card ≤ Fintype.card R) :
    9 ^ M * (manyIn B M).card ≤ 8 ^ M * Fintype.card R ^ (2 * M) := by
  apply (Nat.mul_le_mul_left _ (manyIn_card B M (by omega))).trans
  rw [← mul_pow,← mul_pow, pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have e : Fintype.card R - B.card + B.card = Fintype.card R := by omega
  have u := Nat.mul_le_mul_right (Fintype.card R - 3 * B.card) (show 3*B.card ≤ 2*Fintype.card R by omega)
  have h1 : Fintype.card R - 3 * B.card + 3 * B.card = Fintype.card R := by omega
  nlinarith only [u,congrArg (fun t => B.card*t) e,congrArg (fun t => B.card*t) h1,
    congrArg (fun t => Fintype.card R*t) h1]

end Om
