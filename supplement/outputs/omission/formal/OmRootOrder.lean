import OmDigits
import OmSudan
import Mathlib.Data.Nat.Pairing

/- Sort the actual short list by a fixed key made from the coefficients.
   No ordering of the set of all polynomials is enumerated. -/
namespace Om
open Polynomial Finset
variable {F : Type} [Field F] {q : ℕ}

noncomputable def numeral (u : F ≃ Fin q) (k : ℕ) (p : F[X]) : ℕ :=
  (radixArray k u (fun i => p.coeff i.val)).val

noncomputable def rootKey (u : F ≃ Fin q) (p : F[X]) : ℕ :=
  Nat.pair p.natDegree (numeral u (p.natDegree+1) p)

theorem rootKey_injective (u : F ≃ Fin q) : Function.Injective (rootKey u) := by
  intro p r h
  obtain ⟨hd,he⟩ := Nat.pair_eq_pair.mp h
  rw [← hd] at he
  have he' : (fun i : Fin (p.natDegree+1) => p.coeff i.val) =
      (fun i : Fin (p.natDegree+1) => r.coeff i.val) :=
    (radixArray _ u).injective (Fin.ext he)
  ext i
  by_cases h : i ≤ p.natDegree
  · exact congrFun he' ⟨i,by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < i)]

noncomputable def rootList [Fintype F] (S : Finset F[X]) : List F[X] :=
  letI := LinearOrder.lift' _ (rootKey_injective (Fintype.equivFin F))
  S.sort (· ≤ ·)

theorem rootList_mem [Fintype F] {p : F[X]} {S : Finset F[X]} :
    p ∈ rootList S ↔ p ∈ S := by
  unfold rootList
  exact mem_sort _

theorem rootList_length [Fintype F] (S : Finset F[X]) :
    (rootList S).length = S.card := by
  unfold rootList
  exact length_sort _

theorem rootList_unique [Fintype F] (S : Finset F[X]) :
    (rootList S).Nodup := by
  unfold rootList
  exact sort_nodup _ _

end Om
