import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- R39 §2.3: choose m-1 fixed points so that prediction succeeds at most other points. -/
namespace Om
open Finset
open scoped Classical

variable {P : Type} [Fintype P] [DecidableEq P]

lemma point_count (m : ℕ) (hm : 1 ≤ m) (bad : Finset P → P → Prop) :
    ∑ U ∈ powersetCard m (univ : Finset P), (U.filter (bad U)).card =
    ∑ T ∈ powersetCard (m-1) (univ : Finset P),
        ((univ \ T).filter fun u => bad (insert u T) u).card := by
  simp only [card_filter]
  have rewriteU (U : Finset P) : (∑ i ∈ U, if bad U i then 1 else (0:ℕ)) =
      ∑ i : P, if i ∈ U then (if bad U i then 1 else (0:ℕ)) else 0 := by
    conv_rhs => rw [← sum_filter,show (univ.filter fun i => i ∈ U) = U by ext; simp]
  simp_rw [rewriteU]
  conv_rhs =>
    arg 2
    ext T
    rw [show univ \ T = univ.filter (fun x => x ∉ T) by ext; simp, sum_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_lhs => rw [← sum_filter]
  conv_rhs => rw [← sum_filter]
  refine sum_bij' (fun U _ => U.erase u) (fun T _ => insert u T) ?_ ?_ ?_ ?_ ?_
  · intro U h
    obtain ⟨hU,hu⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_erase_of_mem hu,(mem_powersetCard.mp hU).2]⟩,not_mem_erase _ _⟩
  · intro T h
    obtain ⟨hT,hu⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
      rw [card_insert_of_not_mem hu,(mem_powersetCard.mp hT).2,Nat.sub_add_cancel hm]⟩,
      mem_insert_self _ _⟩
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  · intro U h
    simp only [insert_erase (mem_filter.mp h).2]

theorem held_out (m : ℕ) (hm : 1 ≤ m) (hmP : m ≤ Fintype.card P) (bad : Finset P → P → Prop)
    (h : ∀ U : Finset P, U.card = m → 4 * (U.filter fun i => bad U i).card < m) :
    ∃ T : Finset P, T.card = m - 1 ∧
      4 * ((univ \ T).filter fun u => bad (insert u T) u).card < Fintype.card P - (m - 1) := by
  classical
  let A := powersetCard m (univ : Finset P)
  let B := powersetCard (m-1) (univ : Finset P)
  have ha : A.Nonempty := by
    apply card_pos.mp
    rw [show A = powersetCard m (univ : Finset P) from rfl,card_powersetCard,card_univ]
    exact Nat.choose_pos hmP
  have size : ∑ _ ∈ A, m = ∑ _ ∈ B, (Fintype.card P - (m-1)) := by
    have ht := point_count (P := P) m hm (fun _ _ => True)
    have aux (s : Finset P) [d : DecidablePred (fun _ : P => True)] :
        @filter P (fun _ => True) d s = s := by ext; simp
    simp only [aux] at ht
    calc
      _ = ∑ U ∈ A, U.card := sum_congr rfl (fun _ hu => (mem_powersetCard.mp hu).2.symm)
      _ = ∑ T ∈ B, (univ \ T).card := ht
      _ = _ := sum_congr rfl (fun T ht' => by
        rw [card_sdiff (subset_univ _),card_univ,(mem_powersetCard.mp ht').2])
  by_contra! he
  have hlt : ∑ U ∈ A, 4*(U.filter (bad U)).card < ∑ _ ∈ A, m :=
    sum_lt_sum_of_nonempty ha (fun U hu => h U (mem_powersetCard.mp hu).2)
  rw [size,← mul_sum] at hlt
  dsimp [A] at hlt
  rw [point_count m hm bad,mul_sum] at hlt
  exact (not_lt.mpr (sum_le_sum (s := B) (fun T ht => he T (mem_powersetCard.mp ht).2))) hlt

end Om
