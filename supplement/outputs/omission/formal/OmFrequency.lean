import OmWorlds
import FreshCover

/- An elementary integer-weight proof of the multi-output amplification
   bound. Compare one legal heavy symbol to one particular forbidden word. -/
namespace Om
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false

variable {O R : Type} [Fintype R] [DecidableEq R] [DecidableEq O]

def freq (f : R → O) (y : O) := (univ.filter fun i => f i = y).card

def tilt (D : ℕ) (y z x : O) : ℕ :=
  (if x = y then D else D+1) * (if x = z then D+1 else D)

theorem tilt_mean (f : R → O) (D : ℕ) (y z : O) (hp : 1 ≤ D)
    (h : D * freq f z + 2 * Fintype.card R ≤ D * freq f y) :
    ∑ i, tilt D y z (f i) ≤ (D*(D+1)-1)*Fintype.card R := by
  have h1 (i : R) : tilt D y z (f i) + (if f i = y then D else 0) ≤
      D*(D+1) + (if f i = z then D+1 else 0) := by
    unfold tilt
    split_ifs <;> nlinarith
  have hh := sum_le_sum (s := univ) (fun i _ => h1 i)
  rw [sum_add_distrib,sum_add_distrib] at hh
  simp only [← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  have hc : freq f z ≤ Fintype.card R := card_le_univ _
  change _ + freq f y * D ≤ _ + freq f z * (D+1) at hh
  have ht : D*(D+1) = (D*(D+1)-1)+1 := by
    have : 1 ≤ D*(D+1) := by nlinarith
    omega
  rw [ht] at hh
  nlinarith

theorem tilt_win (f : R → O) (D : ℕ) (y z : O)
    (h : freq f y ≤ freq f z) :
    (D*(D+1))^Fintype.card R ≤ ∏ i, tilt D y z (f i) := by
  let m := Fintype.card R
  have hy := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => f i = y)
  have hz := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => f i = z)
  rw [card_univ] at hy hz
  let a := (univ.filter fun i => ¬f i = y).card
  let c := (univ.filter fun i => ¬f i = z).card
  change freq f y + a = m at hy
  change freq f z + c = m at hz
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h
  simp only [tilt,prod_mul_distrib,prod_ite,prod_const]
  change (D*(D+1))^m ≤ D^freq f y * (D+1)^a * ((D+1)^freq f z * D^c)
  have e1 : a = r+c := by omega
  have e2 : m = freq f y + (r+c) := by omega
  rw [e2,mul_pow,e1,hr,pow_add,pow_add,pow_add,pow_add,pow_add]
  have hb := Nat.pow_le_pow_left (Nat.le_succ D) r
  calc
    _ = D^r * (D^freq f y * D^c * ((D+1)^freq f y * (D+1)^r * (D+1)^c)) := by ring
    _ ≤ (D+1)^r * _ := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

def compareRuns (f : R → O) (y z : O) (N : ℕ) :=
  univ.filter fun r : Fin N → R => freq (f ∘ r) y ≤ freq (f ∘ r) z

theorem pair_error (f : R → O) (D t : ℕ) (y z : O) (hp : 1 ≤ D)
    (h : D * freq f z + 2 * Fintype.card R ≤ D * freq f y) :
    let N := D*(D+1)*t
    2^t * (compareRuns f y z N).card ≤ (Fintype.card R)^N := by
  intro N
  let L := D*(D+1)
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have half : 2^t * (L-1)^N ≤ L^N := by
    have ht := FreshCover.half_block (L-1)
    rw [Nat.sub_add_cancel hL] at ht
    simpa only [N,L,mul_pow,pow_mul] using Nat.pow_le_pow_left ht t
  have hw : (compareRuns f y z N).card * L^N ≤ ((L-1)*Fintype.card R)^N := by
    apply le_trans _ (Nat.pow_le_pow_left (tilt_mean f D y z hp h) N)
    rw [Fintype.sum_pow,← smul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (compareRuns f y z N)))
    apply sum_le_sum
    intro r hr
    simpa only [Fintype.card_fin,Function.comp_apply,L] using
      tilt_win (f ∘ r) D y z (mem_filter.mp hr).2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hL N)
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left (2^t) hw).trans
  rw [mul_pow,← mul_assoc,mul_comm _ (L^N)]
  exact Nat.mul_le_mul_right _ half

end
end Om
