import OmAmplitudes

/- Query hybrid in squared distance over an arbitrary finite ensemble.
   Gates between queries may be any isometries fixing zero. -/
namespace Om
open Finset
noncomputable section
set_option maxHeartbeats 1300000
variable {I A W : Type} [Fintype I] [Fintype W]

structure RoundQ (I A : Type) [Fintype I] where
  port : BitPort I A
  gate : (I → ℂ) → I → ℂ
  unit : ∀ x, mass (gate x) = mass x
  iso : ∀ x y, gap (gate x) (gate y) = gap x y

/-- Last query first. The initial state absorbs gates before the first query. -/
def qrun (x : I → ℂ) (f : A → Bool) : List (RoundQ I A) → I → ℂ
  | [] => x
  | r :: rs => r.gate (probe r.port f (qrun x f rs))

theorem qrun_mass (x : I → ℂ) (hx : mass x = 1) (f : A → Bool) (rs : List (RoundQ I A)) :
    mass (qrun x f rs) = 1 := by
  induction rs with
  | nil => exact hx
  | cons r rs ih => rw [qrun,r.unit,probe_mass,ih]

theorem hybrid_energy (f : A → Bool) (g : W → A → Bool)
    (m : ℕ) (hm : ∀ a, (univ.filter fun u => g u a ≠ f a).card ≤ m)
    (x : I → ℂ) (hx : mass x = 1) (rs : List (RoundQ I A)) :
    ∑ u, gap (qrun x (g u) rs) (qrun x f rs) ≤ 4 * m * (rs.length:ℝ)^2 := by
  induction rs with
  | nil => simp [qrun,gap,mass]
  | cons r rs ih =>
    let y := qrun x f rs
    let z := fun u => qrun x (g u) rs
    let t := (rs.length:ℝ)
    have hq := sum_probe_gap r.port f g m hm y (qrun_mass x hx f rs)
    simp only [qrun,r.iso,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases hn : rs = []
    · subst rs
      simpa [y,qrun] using hq
    have ht : 0 < t := by
      dsimp only [t]
      exact_mod_cast List.length_pos.mpr hn
    apply le_of_mul_le_mul_left _ ht
    have h := sum_le_sum (s := univ) (fun u _ => split_gap
      (probe r.port (g u) (z u)) (probe r.port (g u) y) (probe r.port f y) t)
    simp only [probe_gap,sum_add_distrib,← mul_sum] at h
    apply h.trans
    have hi := mul_le_mul_of_nonneg_left ih (show 0 ≤ t+1 by linarith)
    have hj := mul_le_mul_of_nonneg_left hq (show 0 ≤ t*(t+1) by nlinarith)
    apply (add_le_add hi hj).trans
    dsimp only [t]
    exact le_of_eq (by ring)

theorem hybrid_measurement (f : A → Bool) (g : W → A → Bool)
    (m : ℕ) (hm : ∀ a, (univ.filter fun u => g u a ≠ f a).card ≤ m)
    (x : I → ℂ) (hx : mass x = 1) (rs : List (RoundQ I A)) (S : Finset I) :
    ∑ u, (prob S (qrun x (g u) rs) - prob S (qrun x f rs))^2 ≤ 16 * m * (rs.length:ℝ)^2 := by
  apply (sum_le_sum (s := univ) fun u _ => measurement S _ _
    (qrun_mass x hx (g u) rs) (qrun_mass x hx f rs)).trans
  rw [← mul_sum]
  linarith [hybrid_energy f g m hm x hx rs]

/-- Failure in the empty world or at least one singleton world. -/
theorem stage_failure (f : A → Bool) (g : W → A → Bool)
    (m : ℕ) (hm : ∀ a, (univ.filter fun u => g u a ≠ f a).card ≤ m)
    (x : I → ℂ) (hx : mass x = 1) (rs : List (RoundQ I A)) (S : Finset I)
    (small : 2304 * m * rs.length^2 < Fintype.card W) :
    13/24 ≤ prob S (qrun x f rs) ∨ ∃ u, prob S (qrun x (g u) rs) < 5/8 := by
  by_contra! bad
  have h : ∑ _ : W, (1:ℝ)/144 ≤
      ∑ u, (prob S (qrun x (g u) rs) - prob S (qrun x f rs))^2 := by
    apply sum_le_sum
    intro u _
    have hh : 1/12 ≤ prob S (qrun x (g u) rs) - prob S (qrun x f rs) := by
      linarith [bad.1,bad.2 u]
    nlinarith
  have bound := h.trans (hybrid_measurement f g m hm x hx rs S)
  rw [sum_const,card_univ,nsmul_eq_mul] at bound
  have strict : 2304 * (m:ℝ) * (rs.length:ℝ)^2 < Fintype.card W := by exact_mod_cast small
  linarith

end
end Om
