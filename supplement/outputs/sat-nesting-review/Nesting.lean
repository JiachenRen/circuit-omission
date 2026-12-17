import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Parameter inequalities for R32 (15), R39 §2.3 (Sudan threshold) and R45 (3). -/
namespace Nesting

/-- Answer levels needed after `t` replacements, R45 equation (3). -/
def D : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 7 * D n

theorem D_two : D 2 = 8 := by decide

/-- R39 §2.3: with `q ≥ s^5`, `L = s^2`, degree bound `s` and `s ≥ 3`, the Sudan threshold
    `√(2 q L s)` is below `q/2`, stated squared. -/
theorem sudan_threshold (s q : ℝ) (hs : 3 ≤ s) (hq : s ^ 5 ≤ q) :
    4 * (2 * q * s ^ 2 * s) < q ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h1 : 8 * s ^ 3 < s ^ 5 := by
    have e : s ^ 5 = s ^ 3 * s ^ 2 := by ring
    have h9 : (9 : ℝ) ≤ s ^ 2 := by nlinarith
    rw [e]
    nlinarith [pow_pos hs0 3]
  nlinarith

/-- R32 equation (15): with `q ≥ 64 s^5`, `B = s²`, `T = ⌊q/(2B)⌋`, we get `T² > 2sq`
    (shown via the lower bound `T ≥ q/(4B)` and `q > 32 s^5`). -/
theorem second_moment (s q T : ℝ) (hs : 1 ≤ s) (hq : 64 * s ^ 5 ≤ q) (hT : q / (4 * s ^ 2) ≤ T) :
    2 * s * q < T ^ 2 := by
  have hs0 : 0 < s := by linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hT0 : 0 ≤ q / (4 * s ^ 2) := by positivity
  have h1 : (q / (4 * s ^ 2)) ^ 2 ≤ T ^ 2 := pow_le_pow_left hT0 hT 2
  have h2 : 2 * s * q < (q / (4 * s ^ 2)) ^ 2 := by
    rw [div_pow, lt_div_iff (by positivity)]
    have : 32 * s ^ 5 < q := by linarith [pow_pos hs0 5]
    nlinarith [pow_pos hs0 5, pow_pos hs0 4, pow_pos hs0 2, mul_pos hq0 hs0]
  linarith

/-- Floor step used for `T = ⌊q/(2B)⌋`: `⌊x⌋ ≥ x/2` whenever `x ≥ 2`. -/
theorem floor_half (x : ℝ) (hx : 2 ≤ x) : x / 2 ≤ ⌊x⌋ := by
  have := Int.sub_one_lt_floor x
  linarith

end Nesting
