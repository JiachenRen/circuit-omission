import OmCore

/- One stage, one description of the oracle separation. A legal baseline
   reply can be kept in all but a controlled set of the alternative worlds.
   The bound pays for every possible circuit input, even at small width. -/
namespace Om
open Finset ListSearch
open scoped Classical
set_option maxHeartbeats 1450000
variable {K r : ℕ} {W : Type} [Fintype W] [DecidableEq W]

theorem illegal_card (C : Word r → Bits K) :
    (univ.filter fun y => ¬ Legal C y).card ≤ 2 := by
  by_cases h : (univ.image C).card ≤ 2
  · exact uniform_error C h
  · have e : (univ.filter fun y => ¬ Legal C y) = ∅ := by
      ext y
      exact iff_of_false (fun h' => (mem_filter.mp h').2 (fun s => (h s).elim)) (by simp)
    simp [e]

theorem world_choice (hk : 2 ≤ K) (base : Word r → Bits K)
    (alt : W → Word r → Bits K) (q : ℕ) (reach : Word r → Finset W)
    (size : ∀ x, (reach x).card ≤ q)
    (same : ∀ x u, u ∉ reach x → alt u x = base x) :
    ∃ y, ∃ z : W → Bits K, Legal base y ∧ (∀ u, Legal (alt u) (z u)) ∧
      (2^K - 2) * (univ.filter fun u => z u ≠ y).card ≤ 2 * Fintype.card W ∧
      (univ.filter fun u => z u ≠ y).card ≤ 2^r * q := by
  let G := univ.filter (Legal base)
  let B := fun y => univ.filter fun u => ¬Legal (alt u) y
  have hG : 2^K - 2 ≤ G.card := by
    have ht := filter_card_add_filter_neg_card_eq_card (s := univ) (Legal base)
    rw [card_univ,card_bits] at ht
    have hb := illegal_card base
    dsimp [G]
    omega
  have hsum : ∑ y ∈ G, (B y).card ≤ 2 * Fintype.card W := by
    apply (sum_le_sum_of_subset (subset_univ G)).trans
    simp only [B,card_filter]
    rw [sum_comm]
    apply le_trans (b := ∑ _ : W, 2)
    · apply sum_le_sum
      intro u _
      simpa only [card_filter] using illegal_card (alt u)
    · simp [mul_comm]
  obtain ⟨a,ha⟩ := legal_word hk base
  obtain ⟨y,hy,hm⟩ := exists_min_image G (fun y => (B y).card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hmin : (2^K - 2) * (B y).card ≤ 2 * Fintype.card W := by
    apply (Nat.mul_le_mul_right _ hG).trans
    have hb := (sum_le_sum (s := G) (f := fun _ => (B y).card) hm).trans hsum
    simpa only [sum_const,smul_eq_mul] using hb
  have ok := (mem_filter.mp hy).2
  choose v hv using fun u => legal_word hk (alt u)
  let z := fun u => if Legal (alt u) y then y else v u
  have sub : (univ.filter fun u => z u ≠ y) ⊆ B y := by
    intro u h
    exact mem_filter.mpr ⟨mem_univ _,fun ht => (mem_filter.mp h).2 (if_pos ht)⟩
  refine ⟨y,z,ok,?_,(Nat.mul_le_mul_left _ (card_le_card sub)).trans hmin,?_⟩
  · intro u
    dsimp only [z]
    split
    · assumption
    · exact hv u
  have sub' : B y ⊆ univ.biUnion reach := by
    intro u h
    by_contra hu
    have e : alt u = base := funext fun x => same x u fun hx =>
      hu (mem_biUnion.mpr ⟨x,mem_univ _,hx⟩)
    apply (mem_filter.mp h).2
    rw [e]
    exact ok
  apply (card_le_card (sub.trans sub')).trans
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => q) (fun x _ => size x)).trans
  simp [Word,Fintype.card_fun]

end Om
