import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Computational-basis amplitudes, including any work registers. The
   measurement estimate is for a whole accepting subspace at once. -/
namespace Om
open Finset Complex
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {I A W : Type} [Fintype I] [Fintype W]

def mass (x : I → ℂ) := ∑ i, normSq (x i)
def gap (x y : I → ℂ) := mass (x-y)
def prob (S : Finset I) (x : I → ℂ) := ∑ i ∈ S, normSq (x i)

theorem prob_le (S : Finset I) (x : I → ℂ) : prob S x ≤ mass x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => normSq_nonneg _

theorem amp_ineq (d : ℝ) (x y : ℂ) :
    4*d*(normSq x - normSq y) ≤ 8*normSq (x-y) + d^2*(normSq x + normSq y) := by
  simp only [normSq_apply,sub_re,sub_im]
  nlinarith [sq_nonneg (d*(x.re+y.re)-4*(x.re-y.re)),
    sq_nonneg (d*(x.im+y.im)-4*(x.im-y.im)),
    sq_nonneg (d*(x.re-y.re)),sq_nonneg (d*(x.im-y.im))]

theorem measurement (S : Finset I) (x y : I → ℂ) (hx : mass x = 1) (hy : mass y = 1) :
    (prob S x - prob S y)^2 ≤ 4 * gap x y := by
  let d := prob S x - prob S y
  have h := sum_le_sum (s := S) (fun i _ => amp_ineq d (x i) (y i))
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib] at h
  change 4*d*d ≤ 8*prob S (x-y) + d^2*(prob S x + prob S y) at h
  have hu := add_le_add ((prob_le S x).trans_eq hx) ((prob_le S y).trans_eq hy)
  have hh := mul_le_mul_of_nonneg_left hu (sq_nonneg d)
  change d^2 ≤ 4*mass (x-y)
  nlinarith [prob_le S (x-y)]

theorem split_amp (x y z : ℂ) (t : ℝ) :
    t * normSq (x-z) ≤ (t+1) * normSq (x-y) + t*(t+1) * normSq (y-z) := by
  simp only [normSq_apply,sub_re,sub_im]
  nlinarith [sq_nonneg ((x.re-y.re) - t*(y.re-z.re)),
    sq_nonneg ((x.im-y.im) - t*(y.im-z.im))]

theorem split_gap (x y z : I → ℂ) (t : ℝ) :
    t * gap x z ≤ (t+1) * gap x y + t*(t+1) * gap y z := by
  have h := sum_le_sum (s := univ) (fun i _ => split_amp (x i) (y i) (z i) t)
  simpa only [gap,mass,Pi.sub_apply,sum_add_distrib,← mul_sum] using h

/-- A bit query permutes basis indices. Each addressed block has its own
    involution, ordinarily flipping the answer qubit. -/
structure BitPort (I A : Type) where
  addr : I → A
  flip : I ≃ I
  same : ∀ i, addr (flip i) = addr i
  twice : ∀ i, flip (flip i) = i

def wire (p : BitPort I A) (f : A → Bool) (i : I) :=
  if f (p.addr i) then p.flip i else i

theorem wire_inv (p : BitPort I A) (f : A → Bool) : Function.Involutive (wire p f) := by
  intro i
  unfold wire
  split <;> simp_all [p.same,p.twice]

def perm (p : BitPort I A) (f : A → Bool) : I ≃ I :=
  ⟨wire p f,wire p f,wire_inv p f,wire_inv p f⟩

def probe (p : BitPort I A) (f : A → Bool) (x : I → ℂ) := x ∘ perm p f

theorem probe_mass (p : BitPort I A) (f : A → Bool) (x : I → ℂ) :
    mass (probe p f x) = mass x :=
  Fintype.sum_equiv (perm p f) _ _ (fun _ => rfl)

theorem probe_gap (p : BitPort I A) (f : A → Bool) (x y : I → ℂ) :
    gap (probe p f x) (probe p f y) = gap x y :=
  probe_mass p f (x-y)

theorem change_amp (p : BitPort I A) (f g : A → Bool) (x : I → ℂ) (i : I) :
    normSq (probe p g x i - probe p f x i) ≤
      if g (p.addr i) ≠ f (p.addr i) then 2 * (normSq (x i) + normSq (x (p.flip i))) else 0 := by
  simp only [probe,Function.comp_apply,perm,Equiv.coe_fn_mk,wire]
  cases f (p.addr i) <;> cases g (p.addr i) <;>
    simp [normSq_apply] <;>
    nlinarith [sq_nonneg ((x i).re+(x (p.flip i)).re),sq_nonneg ((x i).im+(x (p.flip i)).im)]

theorem sum_probe_gap (p : BitPort I A) (f : A → Bool) (g : W → A → Bool)
    (m : ℕ) (hm : ∀ a, (univ.filter fun u => g u a ≠ f a).card ≤ m)
    (x : I → ℂ) (hx : mass x = 1) :
    ∑ u, gap (probe p (g u) x) (probe p f x) ≤ 4 * (m:ℝ) := by
  simp only [gap,mass,Pi.sub_apply]
  rw [sum_comm]
  calc
    _ ≤ ∑ i, (m:ℝ) * (2 * (normSq (x i) + normSq (x (p.flip i)))) := by
      apply sum_le_sum
      intro i _
      apply (sum_le_sum (fun u _ => change_amp p f (g u) x i)).trans
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hm _
      · exact mul_nonneg (by norm_num) (add_nonneg (normSq_nonneg _) (normSq_nonneg _))
    _ = _ := by
      have he : ∑ i, normSq (x (p.flip i)) = mass x :=
        Fintype.sum_equiv p.flip _ _ fun _ => rfl
      rw [← mul_sum,← mul_sum,sum_add_distrib,he,← show mass x = ∑ i, normSq (x i) from rfl,hx]
      ring

end
end Om
