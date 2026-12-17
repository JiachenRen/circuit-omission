import WeightedPredictor
import OmTopList

/- R39 §2.2 with the top-L list: fewer than a quarter of the coordinates miss. -/
namespace Om
open Finset
open scoped Classical

theorem update_congr {U A : Type} [DecidableEq U] (v v' : U → A) (i : U)
    (h : ∀ j, j ≠ i → v j = v' j) (a : A) : Function.update v i a = Function.update v' i a := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj,h j hj]

theorem predictor {U A : Type} [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]
    (s : ℕ) (hs : 4096 ≤ s) (S : Finset (U → A)) (v : U → A) (hv : v ∈ S)
    (E : (U → A) → ℝ) (r : A → ℕ) (hr : Function.Injective r)
    (hA : s ^ 2 ≤ Fintype.card A) (hm : 8192 ≤ Fintype.card U)
    (hS : (S.card : ℝ) * (s : ℝ) ^ (Fintype.card U - (Fintype.card U / 8192 + 1)) * 8192
            ≤ (s : ℝ) ^ Fintype.card U)
    (hE_le : ∀ x, E x ≤ WeightedPredictor.wt s S x)
    (hE_ge : WeightedPredictor.wt s S v / 256 ≤ E v) :
    4 * (univ.filter fun i => v i ∉ top (fun a => E (Function.update v i a)) r (s ^ 2)).card
      < Fintype.card U := by
  apply WeightedPredictor.miss_small s hs S v hv E _ _ hm hS hE_le hE_ge
  · exact fun i => top_dominates _ r hr _
  · exact fun i => top_card _ r hr _ hA

end Om
