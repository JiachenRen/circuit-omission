import OmFrequency
import Mathlib.Data.List.OfFn

/- Goldreich's list-mass premise on one instance. No access to the
   hidden list or to a membership test is used to choose an output. -/
namespace Om
open Finset ListSearch
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {O R : Type} [Fintype R] [DecidableEq R] [DecidableEq O] [Nonempty O]

def bias (a : ℕ) := 2*a*(a+2)
def runs (a t : ℕ) := bias a * (bias a + 1) * (t+1)

theorem heavy_gap [Nonempty R] (f : R → O) (L : Finset O) (a : ℕ) (sz : L.card ≤ a)
    (hm : (a+1)*Fintype.card R ≤ (a+2)*(univ.filter fun r => f r ∈ L).card) :
    ∃ y ∈ L, ∀ z ∉ L, bias a * freq f z + 2*Fintype.card R ≤ bias a * freq f y := by
  let C := univ.filter fun i => f i ∈ L
  change _ ≤ (a+2)*C.card at hm
  have hc : 0 < C.card := Nat.pos_of_mul_pos_left
    ((Nat.mul_pos (Nat.succ_pos a) Fintype.card_pos).trans_le hm)
  obtain ⟨i,hi⟩ := card_pos.mp hc
  obtain ⟨y,hy,ma⟩ := L.exists_max_image (freq f) ⟨f i,(mem_filter.mp hi).2⟩
  have hg : C.card ≤ a * freq f y := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := L) (fun r hr => (mem_filter.mp hr).2)]
    apply le_trans _ (Nat.mul_le_mul_right _ sz)
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    exact (card_le_card (filter_subset_filter _ (subset_univ C))).trans (ma z hz)
  refine ⟨y,hy,fun z hz => ?_⟩
  have hb : freq f z + C.card ≤ Fintype.card R := by
    have hd : Disjoint (univ.filter fun i => f i = z) C := by
      apply disjoint_left.mpr
      intro j hj hj'
      exact hz ((mem_filter.mp hj).2 ▸ (mem_filter.mp hj').2)
    rw [freq,← card_union_of_disjoint hd]
    exact card_le_univ _
  have bad : (a+2)*freq f z ≤ Fintype.card R := by
    nlinarith only [hm,Nat.mul_le_mul_left (a+2) hb]
  rw [bias]
  nlinarith only [Nat.mul_le_mul_left a bad,hm,Nat.mul_le_mul_left (a+2) hg]

def plural {N : ℕ} (f : Fin N → O) (d : O) : O :=
  scanBest (fun y => (freq f y : ℝ)) (List.ofFn f) d

theorem plural_best [Fintype O] {N : ℕ} (f : Fin N → O) (d y : O) : freq f y ≤ freq f (plural f d) := by
  by_cases h : ∃ i, f i = y
  · have hy : y ∈ d :: List.ofFn f := List.mem_cons_of_mem _ ((List.mem_ofFn _ _).mpr h)
    have hh := scanBest_le (fun z => (freq f z : ℝ)) _ _ y hy
    change (freq f y : ℝ) ≤ (freq f (plural f d) : ℝ) at hh
    exact_mod_cast hh
  · push_neg at h
    simp [freq,h]

theorem multi_error [Nonempty R] {r K : ℕ} (C : Word r → Bits K)
    (f : R → Bits K) (a t : ℕ) (ha : 1 ≤ a) (L : Finset (Bits K)) (sz : L.card ≤ a)
    (hl : ∀ y ∈ L, Legal C y)
    (hm : (a+1)*Fintype.card R ≤ (a+2)*(univ.filter fun i => f i ∈ L).card)
    (d : Bits K) :
    2^t * (univ.filter fun ρ : Fin (runs a t) → R => ¬ Legal C (plural (f ∘ ρ) d)).card ≤
      Fintype.card R ^ runs a t := by
  obtain ⟨y,_,hy⟩ := heavy_gap f L a sz hm
  have hp : 1 ≤ bias a := by rw [bias]; nlinarith
  let B := univ.filter fun z => ¬ Legal C z
  let bad (z : Bits K) := compareRuns f y z (runs a t)
  apply le_trans (b := 2^t * (B.biUnion bad).card)
  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro ρ hρ
    exact mem_biUnion.mpr ⟨plural (f ∘ ρ) d,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hρ).2⟩,
      mem_filter.mpr ⟨mem_univ _,plural_best _ _ _⟩⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← mul_assoc,← pow_succ']
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  apply le_trans (b := ∑ _ ∈ B, Fintype.card R ^ runs a t)
  · apply sum_le_sum
    intro z hz
    exact pair_error f (bias a) (t+1) y z hp (hy z fun h => (mem_filter.mp hz).2 (hl z h))
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (illegal_card C)

end
end Om
