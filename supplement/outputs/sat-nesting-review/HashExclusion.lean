import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/- R39 §2.1, equation (5). A family of hash maps `f ∈ F` from `V` to a set `W` of
   `k+1` values, each missing one excluded value on `S`. If the family has the
   aggregate pairwise-collision property of a 2-universal family, then
   `|S| ≤ k²`. The record states `|S| < 4·2^{2K}`; here `k = 2^K - 1`. -/
namespace HashExclusion
open Finset

variable {V W F : Type} [DecidableEq V] [DecidableEq W] [Fintype W]
set_option linter.unusedSectionVars false

/-- Ordered collisions between distinct members of `S` under `f`. -/
def collisions (S : Finset V) (f : V → W) : ℕ :=
  (S.offDiag.filter (fun p => f p.1 = f p.2)).card

/-- Fibre of `f` over `w` inside `S`. -/
def fibre (S : Finset V) (f : V → W) (w : W) : Finset V := S.filter (fun v => f v = w)

lemma collisions_eq_sum (S : Finset V) (f : V → W) :
    collisions S f = ∑ w ∈ S.image f, ((fibre S f w).offDiag).card := by
  unfold collisions
  rw [card_eq_sum_card_fiberwise (f := fun p : V × V => f p.1) (t := S.image f)]
  · apply sum_congr rfl
    intro w _
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag, fibre]
    constructor
    · intro hh
      exact ⟨⟨hh.1.1.1, hh.2⟩, ⟨hh.1.1.2.1, hh.1.2.symm.trans hh.2⟩, hh.1.1.2.2⟩
    · intro hh
      exact ⟨⟨⟨hh.1.1, hh.2.1.1, hh.2.2⟩, hh.1.2.trans hh.2.1.2.symm⟩, hh.1.2⟩
  · intro p hp
    simp only [mem_filter, mem_offDiag] at hp
    exact mem_image_of_mem f hp.1.1

lemma sum_fibre_card (S : Finset V) (f : V → W) :
    ∑ w ∈ S.image f, (fibre S f w).card = S.card := by
  unfold fibre
  exact (card_eq_sum_card_fiberwise (fun v hv => mem_image_of_mem f hv)).symm

/-- Cauchy–Schwarz for one map: `|T| (collisions + |S|) ≥ |S|²` where `T` is the image. -/
lemma card_sq_le (S : Finset V) (f : V → W) :
    ((S.card : ℝ))^2 ≤ (S.image f).card * ((collisions S f : ℝ) + S.card) := by
  set T := S.image f
  have hcs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) (fun w => ((fibre S f w).card : ℝ))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : (∑ w ∈ T, ((fibre S f w).card : ℝ)) = S.card := by
    rw [← sum_fibre_card S f]; push_cast; rfl
  have hcol : (collisions S f : ℝ) + S.card = ∑ w ∈ T, ((fibre S f w).card : ℝ)^2 := by
    rw [collisions_eq_sum, ← sum_fibre_card S f]
    push_cast
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast; ring
  rw [hsum] at hcs
  rw [hcol]
  exact hcs

/-- The image misses the excluded value, so it has at most `k` elements when `|W| = k+1`. -/
lemma image_card_le (S : Finset V) (f : V → W) (e : W) (he : e ∉ S.image f) (k : ℕ)
    (hW : Fintype.card W = k + 1) : (S.image f).card ≤ k := by
  have hsub : S.image f ⊆ univ.erase e := by
    intro w hw
    rw [mem_erase]
    exact ⟨fun h => he (h ▸ hw), mem_univ w⟩
  calc (S.image f).card ≤ (univ.erase e).card := card_le_card hsub
    _ = k := by rw [card_erase_of_mem (mem_univ e), card_univ, hW]; rfl

/-- Aggregate 2-universality from the per-pair property. -/
lemma aggregate_collisions (S : Finset V) (Fam : Finset F) (h : F → V → W) (M : ℕ)
    (hpair : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → (Fam.filter (fun f => h f v = h f v')).card * M ≤ Fam.card) :
    (∑ f ∈ Fam, collisions S (h f)) * M ≤ Fam.card * (S.card * S.card - S.card) := by
  have hswap : ∑ f ∈ Fam, collisions S (h f)
      = ∑ p ∈ S.offDiag, (Fam.filter (fun f => h f p.1 = h f p.2)).card := by
    unfold collisions
    simp only [card_filter]
    exact sum_comm
  rw [hswap, sum_mul, ← offDiag_card]
  calc ∑ p ∈ S.offDiag, (Fam.filter (fun f => h f p.1 = h f p.2)).card * M
      ≤ ∑ _p ∈ S.offDiag, Fam.card := by
        apply sum_le_sum
        intro p hp
        rw [mem_offDiag] at hp
        exact hpair p.1 hp.1 p.2 hp.2.1 hp.2.2
    _ = Fam.card * S.offDiag.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Main bound.** If every map in a nonempty 2-universal family misses one value
    on `S` and the codomain has `k+1` values, then `|S| ≤ k²`. -/
theorem card_le_sq (S : Finset V) (Fam : Finset F) (hF : Fam.Nonempty) (h : F → V → W)
    (e : F → W) (k : ℕ) (hW : Fintype.card W = k + 1)
    (hmiss : ∀ f ∈ Fam, e f ∉ S.image (h f))
    (hpair : ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' →
      (Fam.filter (fun f => h f v = h f v')).card * (k + 1) ≤ Fam.card) :
    S.card ≤ k ^ 2 := by
  have hagg := aggregate_collisions S Fam h (k + 1) hpair
  -- per-map Cauchy–Schwarz
  have hper : ∀ f ∈ Fam, ((S.card : ℝ))^2 ≤ k * ((collisions S (h f) : ℝ) + S.card) := by
    intro f hf
    calc ((S.card : ℝ))^2 ≤ (S.image (h f)).card * ((collisions S (h f) : ℝ) + S.card) :=
          card_sq_le S (h f)
      _ ≤ k * ((collisions S (h f) : ℝ) + S.card) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast image_card_le S (h f) (e f) (hmiss f hf) k hW
  have hsumper : (Fam.card : ℝ) * ((S.card : ℝ))^2
      ≤ k * ((∑ f ∈ Fam, (collisions S (h f) : ℝ)) + Fam.card * S.card) := by
    have := sum_le_sum hper
    rw [sum_const, nsmul_eq_mul] at this
    have h2 : ∑ i ∈ Fam, (k : ℝ) * ((collisions S (h i) : ℝ) + S.card)
        = k * ((∑ f ∈ Fam, (collisions S (h f) : ℝ)) + Fam.card * S.card) := by
      rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith
  set n : ℝ := (S.card : ℝ) with hn
  set N : ℝ := (Fam.card : ℝ) with hN
  set c : ℝ := ∑ f ∈ Fam, (collisions S (h f) : ℝ) with hc
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast card_pos.mpr hF
  have hagg' : c * (k + 1) ≤ N * (n * n - n) := by
    have hsub : ((S.card * S.card - S.card : ℕ) : ℝ) = n * n - n := by
      rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; rfl
    have h3 := (Nat.cast_le (α := ℝ)).mpr hagg
    rw [Nat.cast_mul, Nat.cast_mul, hsub, Nat.cast_sum] at h3
    push_cast at h3
    rw [hc, hN]
    exact h3
  -- combine: (k+1)·N n² ≤ (k+1)k(c + N n) and k(k+1)c ≤ kN(n² − n)
  by_contra hcon
  push_neg at hcon
  have hk2 : (k : ℝ)^2 < n := by rw [hn]; exact_mod_cast hcon
  have h1 : N * n^2 ≤ k * (c + N * n) := hsumper
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (sq_nonneg _) hk2
  have hP : 0 < N * n := mul_pos hN0 hnpos
  have hA := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ k + 1)
  have hB := mul_le_mul_of_nonneg_left hagg' hk0
  have hC := mul_pos hP (sub_pos.mpr hk2)
  nlinarith [hA, hB, hC]

end HashExclusion
