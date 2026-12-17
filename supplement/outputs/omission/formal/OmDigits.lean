import OmBase
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

/- The two large counting domains are never ranked by enumerating
   their elements. A product is encoded by a multiply and an add.
   The coordinates of a function form a digit vector, low digit first. -/
namespace Om
open Finset
variable {X Y : Type} {n j m N b : ℕ}

def radixArray (j : ℕ) (u : X ≃ Fin n) : (Fin j → X) ≃ Fin (n^j) :=
  (Equiv.arrowCongr (Equiv.refl (Fin j)) u).trans finFunctionFinEquiv

def radixPair (u : X ≃ Fin n) (v : Y ≃ Fin m) : X × Y ≃ Fin (n*m) :=
  (Equiv.prodCongr u v).trans finProdFinEquiv

theorem radix_pair_val (u : X ≃ Fin n) (v : Y ≃ Fin m) (x : X) (y : Y) :
    (radixPair u v (x,y)).val = (v y).val + m * (u x).val := by
  rfl

theorem radix_array_val (u : X ≃ Fin n) (x : Fin j → X) :
    (radixArray j u x).val = ∑ i, (u (x i)).val * n ^ i.val := by
  rfl

def wordPosition {I : Type} (order : I ≃ Fin j) (field : X ≃ Fin n) (N : ℕ) :
    ((I → X) × Fin N) ≃ Fin (n^j*N) :=
  radixPair ((Equiv.arrowCongr order field).trans finFunctionFinEquiv) (Equiv.refl _)

def pairRank {I : Type} (order : I ≃ Fin j) (field : X ≃ Fin n) (s m : ℕ) :
    ((I → X) × Fin (s^m)) ≃ Fin (n^j*s^m) :=
  wordPosition order field (s^m)

def orderedSites [Fintype X] (field : X ≃ Fin n) (U : Finset X) :
    {x : X // x ∈ U} ≃ Fin U.card := by
  letI := LinearOrder.lift' field field.injective
  exact (U.orderIsoOfFin rfl).toEquiv.symm

class CountCode (X : Type) where
  bound : ℕ
  rank : X ≃ Fin bound

def label (b : ℕ) [c : CountCode X] (x : X) : Bits b :=
  fun i => if (c.rank x).val.testBit i.val then 1 else 0

theorem label_injective [Fintype X] [c : CountCode X] (h : Fintype.card X ≤ 2^b) :
    Function.Injective (label (X := X) b) := by
  have bound : c.bound ≤ 2^b := by
    rw [Fintype.card_congr c.rank,Fintype.card_fin] at h
    exact h
  intro x y e
  apply c.rank.injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < b
  · have he := congrFun e ⟨i,hi⟩
    simp only [label] at he
    split at he <;> split at he <;> simp_all
  · have lim := bound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi))
    rw [Nat.testBit_lt_two_pow ((c.rank x).isLt.trans_le lim),
        Nat.testBit_lt_two_pow ((c.rank y).isLt.trans_le lim)]

end Om
