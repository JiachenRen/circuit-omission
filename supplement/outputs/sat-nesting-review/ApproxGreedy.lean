import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- R38 counting lemma (soundness half) and R40 greedy choice with approximate counts. -/
namespace ApproxGreedy
open Finset

set_option linter.unusedSectionVars false

/-- **R38, soundness of the walk test.** If each of `M` bins is hit at no fewer than half of
    `t` times, and at each time at most `n` bins are hit, then `M ≤ 2n`. -/
theorem bins_le {B T : Type} [Fintype B] [Fintype T] (hit : T → B → Prop)
    [∀ τ b, Decidable (hit τ b)] (n : ℕ) (ht : 0 < Fintype.card T)
    (hhalf : ∀ b, Fintype.card T ≤ 2 * (univ.filter (fun τ => hit τ b)).card)
    (hrow : ∀ τ, (univ.filter (fun b => hit τ b)).card ≤ n) :
    Fintype.card B ≤ 2 * n := by
  have hdouble : ∑ b : B, (univ.filter (fun τ => hit τ b)).card
      = ∑ τ : T, (univ.filter (fun b => hit τ b)).card := by
    simp only [card_filter]
    exact sum_comm
  have h1 : Fintype.card B * Fintype.card T ≤ 2 * ∑ τ : T, (univ.filter (fun b => hit τ b)).card := by
    rw [← hdouble, mul_sum]
    calc Fintype.card B * Fintype.card T = ∑ _b : B, Fintype.card T := by
          rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ b : B, 2 * (univ.filter (fun τ => hit τ b)).card := sum_le_sum (fun b _ => hhalf b)
  have h2 : ∑ τ : T, (univ.filter (fun b => hit τ b)).card ≤ Fintype.card T * n := by
    calc ∑ τ : T, (univ.filter (fun b => hit τ b)).card ≤ ∑ _τ : T, n := sum_le_sum (fun τ _ => hrow τ)
      _ = Fintype.card T * n := by rw [sum_const, card_univ, smul_eq_mul]
  have : Fintype.card B * Fintype.card T ≤ (2 * n) * Fintype.card T := by nlinarith
  exact Nat.le_of_mul_le_mul_right this ht

/-- Bins hit at one time are the image of the set under the hash, so at most `|S|` of them. -/
theorem row_bound {B V : Type} [Fintype B] [DecidableEq B] (S : Finset V) (h : V → B) :
    (univ.filter (fun b => ∃ y ∈ S, h y = b)).card ≤ S.card := by
  have : univ.filter (fun b => ∃ y ∈ S, h y = b) = S.image h := by
    ext b; simp [mem_image]
  rw [this]; exact card_image_le

/-- **R40 greedy step.** With estimates within a factor 256 of the true counts, the cell of
    largest estimate has true count at least a 256th of the best. -/
theorem approx_argmax {E : Type} (cells : Finset E) (cnt est : E → ℝ)
    (hlo : ∀ e ∈ cells, cnt e / 256 ≤ est e) (hhi : ∀ e ∈ cells, est e ≤ cnt e)
    (e' : E) (he' : e' ∈ cells) (hmax : ∀ e ∈ cells, est e ≤ est e') :
    ∀ e ∈ cells, cnt e ≤ 256 * cnt e' := by
  intro e he
  have := (hlo e he).trans ((hmax e he).trans (hhi e' he'))
  linarith

/-- **R40, bound (9) in exact form.** A quantity shrinking by a factor `1 − 1/(1024 n)` at each of
    `n²` steps from `2^h` is below one once `h · ln 2 < n/1024`. -/
theorem shrink (n h : ℕ) (hn : 0 < n) (hh : (h : ℝ) * Real.log 2 < n / 1024) :
    (2 : ℝ) ^ h * (1 - 1 / (1024 * n)) ^ (n ^ 2) < 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ 1 - 1 / (1024 * n) := by
    have : 1 / (1024 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith
  have hexp : (1 - 1 / (1024 * (n : ℝ))) ≤ Real.exp (-(1 / (1024 * n))) := by
    have := Real.add_one_le_exp (-(1 / (1024 * (n : ℝ))))
    linarith
  have hpow : (1 - 1 / (1024 * (n : ℝ))) ^ (n ^ 2) ≤ Real.exp (-(1 / (1024 * n))) ^ (n ^ 2) :=
    pow_le_pow_left hx hexp _
  rw [← Real.exp_nat_mul] at hpow
  have h2 : (2 : ℝ) ^ h = Real.exp (h * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hn2 : ((n ^ 2 : ℕ) : ℝ) * -(1 / (1024 * (n : ℝ))) = -(n / 1024) := by
    push_cast; field_simp; ring
  rw [hn2] at hpow
  calc (2 : ℝ) ^ h * (1 - 1 / (1024 * n)) ^ (n ^ 2)
      ≤ Real.exp (h * Real.log 2) * Real.exp (-(n / 1024)) := by
        rw [h2]; exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (h * Real.log 2 - n / 1024) := by rw [← Real.exp_add]; ring_nf
    _ < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by linarith)

end ApproxGreedy
