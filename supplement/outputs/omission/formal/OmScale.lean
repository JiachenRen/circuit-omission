import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- The exponent in the output length is measured in the number of free
   input wires. Explicit thresholds here trade constants for a simpler audit. -/
namespace Om
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000

def width (r : ℕ) := max 2 ((Nat.clog 2 (r+2))^2)
def guess (l : ℕ) := 2^112 * l^9
def resize (l : ℕ) := 112 + 9*(Nat.log 2 l + 1)
def block (l : ℕ) := 8192*((60*l+1)^2+7)
def space (l : ℕ) := 2^36*l^3

theorem width_eq (l : ℕ) (hl : 1 ≤ l) :
    width (2^(60*l)) = (60*l+1)^2 := by
  have ht : 2 ≤ 2^(60*l) := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have he : Nat.clog 2 (2^(60*l)+2) = 60*l+1 := by
    have h1 := (Nat.pow_lt_iff_lt_clog (by decide : 1 < 2)).mp
      (show 2^(60*l) < 2^(60*l)+2 by omega)
    have h2 := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
      (show 2^(60*l)+2 ≤ 2^(60*l+1) by rw [pow_succ]; omega)
    omega
  rw [width,he,max_eq_right (by nlinarith)]

theorem exponential_base (l : ℕ) (hl : 512 ≤ l) : 2^160*l^9 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h : (l+1)^9 ≤ 2*l^9 := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < (16:ℕ)) 9)
      calc
        _ = (16*(l+1))^9 := (mul_pow ..).symm
        _ ≤ (17*l)^9 := Nat.pow_le_pow_left (by omega) _
        _ = 17^9*l^9 := mul_pow ..
        _ ≤ 16^9*2*l^9 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := mul_assoc ..
    rw [pow_succ]
    exact (Nat.mul_le_mul_left _ h).trans (by rw [mul_left_comm,mul_comm 2]; exact Nat.mul_le_mul_right _ ih)

theorem shrink_once (l : ℕ) : guess l ≤ 2^resize l := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
  rw [resize,pow_add,mul_comm 9, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)

theorem shrink_twice (l : ℕ) (hl : 2^512 ≤ l) : guess (resize l) ≤ l := by
  let u := Nat.log 2 l
  have hu : 512 ≤ u := by
    apply le_of_not_gt
    intro h
    exact (not_lt_of_ge hl) ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).trans_le
      (Nat.pow_le_pow_right (by decide) h))
  have hr : resize l ≤ 16*u := by change 112+9*(u+1) ≤ _; omega
  calc
    _ ≤ 2^112*(16*u)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _)
    _ = (2^112*16^9)*u^9 := by rw [mul_pow, mul_assoc]
    _ ≤ 2^160*u^9 := Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ 2^u := exponential_base u hu
    _ ≤ l := Nat.pow_log_le_self 2 (by omega)

theorem block_size (l : ℕ) (hl : 512 ≤ l) : block l ≤ 2^25*l^2 := by
  rw [block]
  nlinarith

theorem length_caps (l : ℕ) (hl : 512 ≤ l) :
    4*block l ≤ 2^(80*l) ∧
    (80*l)*(2*block l+2) ≤ space l ∧
    96*l*block l ≤ space l ∧ space l < 2^l/1024 ∧
    (60*l+1)^2 ≤ space l := by
  have hb := block_size l hl
  have h1 := Nat.mul_le_mul_left l hb
  have hp : l^2 ≤ l^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : l^3 ≤ l^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have h3 := exponential_base l hl
  have h4 : 2^l ≤ 2^(80*l) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : 1024*(space l+1) ≤ 2^l := by
    rw [space]
    nlinarith only [h2,h3,show 1 ≤ l^3 from Nat.one_le_pow _ _ (by omega)]
  have h6 : space l < 2^l/1024 := (Nat.le_div_iff_mul_le (by decide : 0 < 1024)).mpr
    (by rw [mul_comm]; exact h5)
  refine ⟨?_,?_,?_,h6,?_⟩
  · nlinarith only [hb,hp,h2,h3,h4,Nat.zero_le (l^3)]
  · rw [space]
    nlinarith only [h1,hp,show l ≤ l^2 by nlinarith,Nat.zero_le l]
  · rw [space]
    nlinarith only [h1,Nat.zero_le (l^3)]
  · rw [space]; nlinarith

theorem short_guesses (l : ℕ) (hl : 512 ≤ l) (u v : ℕ)
    (hu : u ≤ space l) (hv : v ≤ space l) :
    u ≤ guess l ∧ u*v ≤ guess l ∧ 2*(u+1)*(u*v+u) ≤ guess l := by
  let d := space l
  have hd : 1 ≤ d := by dsimp [d,space]; exact Nat.mul_pos (by decide) (pow_pos (by omega) _)
  have t : u*v+u ≤ 2*d^2 := by
    have hh : u*v ≤ d*d := Nat.mul_le_mul hu hv
    nlinarith
  have ht : 2*(u+1) ≤ 4*d := by change u ≤ d at hu; omega
  have hz : (4*d)*(2*d^2) ≤ guess l := by
    dsimp [d,space,guess]; ring_nf; omega
  have hz' : 2*d^2 ≤ guess l := (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*d)).trans hz
  exact ⟨by omega, by omega, (Nat.mul_le_mul ht t).trans hz⟩

theorem numeric_budget (l : ℕ) (hl : 512 ≤ l) :
    let n := 2^l
    let Q := 2^(5*l+6)
    let j := Q*Q*(n+1)
    let s := 2^(16*l)
    let q := 2^(80*l)
    let m := block l
    j*(n+1) ≤ 2^(60*l) ∧ 4096 ≤ s ∧ j ≤ s ∧ s^5 ≤ q ∧ 4*m ≤ q ∧
      q^m ≤ 2^(space l) ∧ q^m*s^m ≤ 2^(space l) ∧ 2 ≤ n ∧ 64*n^5 ≤ Q ∧
      (j+1)*((q*q)^(m-1)*(q/3/s+1)) ≤ 2^(space l) ∧ space l < n/1024 := by
  intro n Q j s q m
  have hn : 2 ≤ n := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hn' : n+1 ≤ 2^(l+1) := by rw [pow_succ]; change 2 ≤ 2^l at hn; dsimp [n]; omega
  have hj : j ≤ s := by
    apply (Nat.mul_le_mul_left (Q*Q) hn').trans
    dsimp [Q,s]
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hq : s^5 ≤ q := by
    dsimp [s,q]
    rw [← pow_mul,show 16*l*5 = 80*l by omega]
  obtain ⟨hm,hb,ha,hh,_⟩ := length_caps l hl
  refine ⟨?_,?_,hj,hq,hm,?_,?_,hn,?_,?_,hh⟩
  · apply (Nat.mul_le_mul hj hn').trans
    dsimp [s]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (n := 2) (i := 12) (by decide) (by omega)
  · dsimp [q,m]
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hb,Nat.zero_le l, Nat.zero_le (l*block l)])
  · dsimp [q,m,s]
    rw [← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [ha])
  · dsimp [Q,n]
    rw [← pow_mul,pow_add,show 5*l=l*5 by omega,mul_comm]
    exact le_rfl
  · have hq' : s < q := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 16*l < 80*l)
    have hlast : q/3/s+1 ≤ q := by
      have hv := Nat.div_le_self (q/3) s; omega
    apply (Nat.mul_le_mul (hj.trans_lt hq' : j+1 ≤ q)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity : 0 < q*q) (Nat.sub_le m 1)) hlast)).trans
    dsimp [q,m]
    rw [← pow_add,← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hb])
end Om
