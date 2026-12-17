import OmHierarchy
import OmRandom
import OmStageSize

/- Repeated independent tapes followed by the existential-universal
   translation test. Amplification is chosen before counting shifts. -/
namespace Om
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

def accuracy (m : ℕ) := 16*(m+1)
def tapeLength (m : ℕ) := m*(2*(6*accuracy m))

theorem tape_gap (m : ℕ) : tapeLength m + 1 < 2^accuracy m := by
  have h : 4 ≤ accuracy m := by rw [accuracy]; omega
  apply lt_of_lt_of_le _ (square_pow _ h)
  unfold tapeLength accuracy
  nlinarith

def splitTape (m : ℕ) : Bits (tapeLength m) ≃ (Fin (2*(6*accuracy m)) → Bits m) :=
  Fintype.equivOfCardEq (by
    rw [card_bits,Fintype.card_fun,Fintype.card_fin,card_bits,← pow_mul,tapeLength])

def boosted {m} (A : Bits m → Bool) (v : Bits (tapeLength m)) :=
  strictMajority (A ∘ splitTape m v) false

theorem boosted_error (m : ℕ) (A : Bits m → Bool) (yes : Bool)
    (h : 3*(univ.filter fun v => A v ≠ yes).card ≤ 2^m) :
    2^accuracy m * (univ.filter fun v => boosted A v ≠ yes).card ≤ 2^tapeLength m := by
  have hb := majority_error A yes false (6*accuracy m) (by rwa [card_bits])
  have hc := Nat.mul_le_mul_right (2^accuracy m)
    (show (univ.filter fun v => boosted A v ≠ yes).card ≤
      (univ.filter fun r : Fin (2*(6*accuracy m)) → Bits m =>
        strictMajority (fun i => A (r i)) false ≠ yes).card from
      card_le_card_of_injOn (splitTape m)
        (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
        (splitTape m).injective.injOn)
  rw [card_bits,← pow_mul,← tapeLength] at hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (8:ℕ)^(6*accuracy m) by positivity)
  rw [mul_right_comm]
  rw [mul_comm (2^tapeLength m)]
  apply le_trans _ hb
  exact Nat.mul_le_mul (twelve_runs _) (by
    exact Nat.le_of_mul_le_mul_right hc (by positivity))

theorem translated_iff (m : ℕ) (A : Bits m → Bool) (yes : Bool)
    (h : 3*(univ.filter fun v => A v ≠ yes).card ≤ 2^m) :
    covers (univ.filter fun v => boosted A v = true) ↔ yes = true := by
  have he := boosted_error m A yes h
  have ht := tape_gap m
  cases yes with
  | true =>
    apply iff_of_true _ rfl
    apply dense_cover
    have hh : 2 ≤ 2^accuracy m := by
      apply Nat.pow_le_pow_right (n := 2) (i := 1) (by decide)
      rw [accuracy]; omega
    apply le_trans _ he
    apply Nat.mul_le_mul hh
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun hi' => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨mem_univ _,hi'⟩)⟩
  | false =>
    apply iff_of_false _ (by decide)
    apply sparse_no_cover
    simp only [Bool.not_eq_false] at he
    by_cases hz : (univ.filter fun v => boosted A v = true).card = 0
    · rw [hz,mul_zero]; positivity
    exact (Nat.mul_lt_mul_of_pos_right ht (Nat.pos_of_ne_zero hz)).trans_le he

end
end Om
