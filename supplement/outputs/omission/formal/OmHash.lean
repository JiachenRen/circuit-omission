import OmBase
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Prod

/- Linear and affine hash families over the two-element field. -/
namespace Om
open Finset

abbrev Mat (K b : ℕ) := Matrix (Fin K) (Fin b) (ZMod 2)
abbrev Aff (K b : ℕ) := Mat K b × Bits K

def Aff.apply {K b : ℕ} (h : Aff K b) (x : Bits b) : Bits K := h.1.mulVec x + h.2

theorem card_mat (K b : ℕ) : Fintype.card (Mat K b) = 2 ^ (K * b) := by
  change Fintype.card (Fin K → Fin b → ZMod 2) = _
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      ← pow_mul, mul_comm b K]

theorem card_aff (K b : ℕ) : Fintype.card (Aff K b) = 2 ^ (K * b + K) := by
  rw [Fintype.card_prod,card_mat,card_bits,pow_add]

/-- A nonzero vector is killed by exactly a `2^{-K}` fraction of the matrices. -/
theorem linear_kernel (K b : ℕ) (d : Bits b) (hd : d ≠ 0) :
    (univ.filter fun A : Mat K b => A.mulVec d = 0).card * 2 ^ K = Fintype.card (Mat K b) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  let put (u : Bits K) : Mat K b := Matrix.of (fun t j => if j = i then u t * (d i)⁻¹ else 0)
  have hp (u : Bits K) : (put u).mulVec d = u := by
    funext t
    simp [put,Matrix.mulVec,Matrix.dotProduct,ite_mul,hi,mul_assoc]
  rw [← card_bits K, ← card_univ (α := Bits K), ← card_product, ← card_univ]
  apply card_bij' (fun p _ => p.1 + put p.2) (fun A _ => (A - put (A.mulVec d), A.mulVec d))
  · intros; exact mem_univ _
  · intro A _
    simp [Matrix.sub_mulVec,hp]
  · rintro ⟨A,u⟩ h
    have ha := (mem_filter.mp (mem_product.mp h).1).2
    simp only [Matrix.add_mulVec,ha,hp,zero_add,add_sub_cancel_right]
  · intro A _
    simp

theorem linear_collision (K b : ℕ) (v v' : Bits b) (h : v ≠ v') :
    (univ.filter fun A : Mat K b => A.mulVec v = A.mulVec v').card * 2 ^ K
      = Fintype.card (Mat K b) := by
  simpa only [Matrix.mulVec_sub, sub_eq_zero] using linear_kernel K b (v-v') (sub_ne_zero.mpr h)

theorem affine_hit (K b : ℕ) (x : Bits b) (y : Bits K) :
    (univ.filter fun h : Aff K b => h.apply x = y).card * 2 ^ K = Fintype.card (Aff K b) := by
  have e : (univ.filter fun h : Aff K b => h.apply x = y).card = (univ : Finset (Mat K b)).card := by
    refine card_bij' (fun h _ => h.1) (fun A _ => (A,y-A.mulVec x)) ?_ ?_ ?_ ?_
    · intros; exact mem_univ _
    · intro A _
      simp [Aff.apply]
    · intro h hh
      change (h.1,y-h.1.mulVec x) = h
      rw [← (mem_filter.mp hh).2]
      simp [Aff.apply]
    · intros; rfl
  rw [e,card_univ,Fintype.card_prod,card_bits]

theorem affine_pair (K b : ℕ) (x x' : Bits b) (hx : x ≠ x') (y : Bits K) :
    (univ.filter fun h : Aff K b => h.apply x = y ∧ h.apply x' = y).card * 2 ^ (2 * K)
      = Fintype.card (Aff K b) := by
  have e : (univ.filter fun h : Aff K b => h.apply x = y ∧ h.apply x' = y).card =
      (univ.filter fun A : Mat K b => A.mulVec x = A.mulVec x').card := by
    refine card_bij' (fun h _ => h.1) (fun A _ => (A,y-A.mulVec x)) ?_ ?_ ?_ ?_
    · intro h hh
      obtain ⟨h1,h2⟩ := (mem_filter.mp hh).2
      exact mem_filter.mpr ⟨mem_univ _,add_right_cancel (h1.trans h2.symm)⟩
    · intro A h
      simp [Aff.apply,(mem_filter.mp h).2]
    · intro h hh
      change (h.1,y-h.1.mulVec x) = h
      rw [← (mem_filter.mp hh).2.1]
      simp [Aff.apply]
    · intros; rfl
  rw [e,two_mul,pow_add,← mul_assoc,linear_collision K b x x' hx,Fintype.card_prod,card_bits]

end Om
