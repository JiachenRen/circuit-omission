import OmScale

/- A cofinal sequence of fresh lengths. All comparisons are integral,
   including the split at r = n/2. -/
namespace Om
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

theorem square_pow (l : ℕ) (hl : 4 ≤ l) : l^2 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ 2 l]; nlinarith

def nextSize (b cut : ℕ) := 2^(cut+8*b+20+1)

theorem stage_arithmetic (b cut l : ℕ) (big : 8*b+20 ≤ l) (hl : cut < l) :
    let n := 2^(l+1)
    ∃ m : ℕ, cut < n ∧ 1 ≤ m ∧ 2304 * m * (n^b)^2 < 2^n ∧
    ∀ r d : ℕ, (2^width r - 2)*d ≤ 2 * 2^n → d ≤ 2^r * n^b → d ≤ m := by
  let n := 2^(l+1)
  change ∃ m : ℕ, cut < n ∧ 1 ≤ m ∧ 2304 * m * (n^b)^2 < 2^n ∧
    ∀ r d : ℕ, (2^width r - 2)*d ≤ 2 * 2^n → d ≤ 2^r * n^b → d ≤ m
  let t := (l+1)*b
  let c := 2*t + 12
  have lower : 4*t + 16 ≤ l^2 := by
    dsimp [t]
    nlinarith [Nat.mul_le_mul_right l big]
  have bound := square_pow l (by omega)
  have split : n = 2^l * 2 := pow_succ ..
  have room : c + t ≤ 2^l := by dsimp only [c]; omega
  have he : n^b = 2^t := (pow_mul 2 (l+1) b).symm
  refine ⟨2^(n-c),?_,Nat.one_le_pow _ _ (by decide),?_,?_⟩
  · have hlb : l ≤ l^2 := by nlinarith
    omega
  · rw [he,← pow_mul,mul_assoc,← pow_add]
    calc
      _ < 2^12 * 2^(n-c+t*2) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2^n := by
        rw [← pow_add]
        congr 1
        omega
  · intro r d frac few
    by_cases hr : r ≤ 2^l
    · rw [he,← pow_add] at few
      exact few.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have logbig := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mp
      (show 2^l < r+2 by omega)
    have hk : c+2 ≤ width r := by
      apply le_trans _ (le_max_right _ _)
      apply le_trans _ (Nat.pow_le_pow_left (Nat.le_of_lt logbig) 2)
      dsimp only [c]
      omega
    have hq : 2^(c+1) ≤ 2^width r - 2 := by
      have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      rw [pow_succ] at hb
      have hv : 2 ≤ 2^(c+1) := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
      omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(c+1) by positivity)
    apply (Nat.mul_le_mul_right d hq).trans
    apply frac.trans
    rw [← pow_add,← pow_succ' 2 n]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem explicit_size (b cut : ℕ) :
    let n := nextSize b cut
    ∃ m : ℕ, cut < n ∧ 1 ≤ m ∧ 2304 * m * (n^b)^2 < 2^n ∧
    ∀ r d : ℕ, (2^width r - 2)*d ≤ 2 * 2^n → d ≤ 2^r * n^b → d ≤ m :=
  stage_arithmetic b cut (cut+8*b+20) (by omega) (by omega)

theorem stage_size (b cut : ℕ) :
    ∃ n m : ℕ, cut < n ∧ 1 ≤ m ∧ 2304 * m * (n^b)^2 < 2^n ∧
    ∀ r d : ℕ, (2^width r - 2)*d ≤ 2 * 2^n → d ≤ 2^r * n^b → d ≤ m :=
  ⟨nextSize b cut,explicit_size b cut⟩

end Om
