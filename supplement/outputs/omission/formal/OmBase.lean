import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fin

/- Shared conventions for the two-point omission formalization. -/
namespace Om
open Finset

/-- Bit vectors over the two-element field, used for hashing. -/
abbrev Bits (n : ℕ) := Fin n → ZMod 2

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, ZMod.card]

/-- A fixed injection of a finite type into bit vectors, by the binary digits of its
    position in a canonical enumeration. -/
noncomputable def toBits {T : Type} [Fintype T] (b : ℕ) (t : T) : Bits b :=
  fun i => if Nat.testBit (Fintype.equivFin T t : ℕ) i then 1 else 0

theorem toBits_injective {T : Type} [Fintype T] {b : ℕ} (h : Fintype.card T ≤ 2 ^ b) :
    Function.Injective (toBits (T := T) b) := by
  intro x y hxy
  apply (Fintype.equivFin T).injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have ht := congrFun hxy ⟨i,hi⟩
    simp only [toBits] at ht
    split at ht <;> split at ht <;> simp_all
  · have hi' := h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow ((Fintype.equivFin T x).isLt.trans_le hi'),
        Nat.testBit_lt_two_pow ((Fintype.equivFin T y).isLt.trans_le hi')]

end Om
