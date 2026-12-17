import OmHash
import OmTail
import ApproxGreedy
import Mathlib.Data.Real.Basic
import Mathlib.Order.Nat

/- Approximate counting by a three-quantifier test with independent affine hashes. -/
namespace Om
open Finset
open scoped Classical

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {a : ℕ} (ι : X → Bits a)

/-- Number of the `2(k+1)` hashes under which some member of `S` lands in bin `y`. -/
noncomputable def binHits (S : Finset X) {k : ℕ} (hs : Fin (2 * (k + 1)) → Aff k a) (y : Bits k) : ℕ :=
  (univ.filter fun i => ∃ x ∈ S, (hs i).apply (ι x) = y).card

/-- Some tuple of `2(k+1)` hashes hits every one of the `2^k` bins at least `k+1` times. -/
def Test (S : Finset X) (k : ℕ) : Prop :=
  ∃ hs : Fin (2 * (k + 1)) → Aff k a, ∀ y : Bits k, k + 1 ≤ binHits ι S hs y

theorem test_sound (S : Finset X) (k : ℕ) (h : Test ι S k) : 2 ^ k ≤ 2 * S.card := by
  obtain ⟨hs,hh⟩ := h
  rw [← card_bits k]
  apply ApproxGreedy.bins_le (fun i y => ∃ x ∈ S, (hs i).apply (ι x) = y) _
    (by simp)
  · intro y
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (hh y)
  · exact fun i => ApproxGreedy.row_bound S (fun x => (hs i).apply (ι x))

lemma missed_fraction {X H : Type} [Fintype H] [DecidableEq X] (S : Finset X)
    (ok : H → X → Prop) [∀ f x, Decidable (ok f x)] (M : ℕ) (hp : 0 < M)
    (h : 64*M ≤ S.card)
    (one : ∀ x, (univ.filter fun f => ok f x).card * M = Fintype.card H)
    (two : ∀ x y, x ≠ y → (univ.filter fun f => ok f x ∧ ok f y).card * (M*M) = Fintype.card H) :
    64 * (univ.filter fun f => ¬ ∃ x ∈ S, ok f x).card ≤ Fintype.card H := by
  classical
  let c (f : H) := (S.filter (ok f)).card
  let L := S.card
  let N := Fintype.card H
  have h1 : ∑ f, c f * M = L*N := by
    simp only [c, card_filter, sum_mul]
    rw [sum_comm]
    simp only [← sum_mul,← card_filter,one,sum_const,smul_eq_mul]
  have h2 : ∑ f, (c f * M)^2 ≤ L * ((L+M)*N) := by
    have he (f : H) : (c f * M)^2 =
        ∑ x ∈ S, ∑ y ∈ S, if ok f x ∧ ok f y then M*M else 0 := by
      rw [pow_two, mul_mul_mul_comm]
      simp only [c,card_filter,sum_mul,mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases a : ok f x <;> by_cases b : ok f y <;> simp [a,b]
    simp_rw [he]
    rw [sum_comm]
    calc
      _ ≤ ∑ _ ∈ S, (L+M)*N := by
        apply sum_le_sum
        intro x hx
        rw [sum_comm]
        calc
          _ ≤ ∑ y ∈ S, (N + if x = y then M*N else 0) := by
            apply sum_le_sum
            intro y _
            rw [← sum_filter,sum_const,smul_eq_mul]
            by_cases hxy : x = y
            · subst y
              simp only [and_self,if_true,← mul_assoc,one]
              dsimp only [N]
              rw [mul_comm (Fintype.card H)]
              exact Nat.le_add_left _ _
            · rw [if_neg hxy,add_zero,two x y hxy]
          _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq,if_pos hx,add_mul]
      _ = _ := by rw [sum_const,smul_eq_mul]
  let B := univ.filter fun f => ¬ ∃ x ∈ S, ok f x
  have h3 : B.card * L^2 + 2*L*(L*N) ≤ L*((L+M)*N) + N*L^2 := by
    rw [← h1, mul_sum]
    have aux (f : H) :
        (if ¬ ∃ x ∈ S, ok f x then L^2 else 0) + 2*L*(c f*M) ≤ (c f*M)^2 + L^2 := by
      split
      · rename_i hf
        have hz : c f = 0 := by
          apply card_eq_zero.mpr
          exact eq_empty_iff_forall_not_mem.mpr
            (fun x hx => hf ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
        simp [hz]
      · have v : (2:ℤ)*L*(c f*M) ≤ (↑(c f*M):ℤ)^2 + (L:ℤ)^2 := by
          push_cast; nlinarith [sq_nonneg ((c f:ℤ) * M - L)]
        rw [zero_add]
        exact_mod_cast v
    have u := sum_le_sum (s := univ) (fun f _ => aux f)
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
        card_univ] at u
    exact u.trans (Nat.add_le_add_right h2 _)
  have hl : 0 < L := by dsimp [L]; omega
  have h4 : B.card*L ≤ M*N := by
    apply Nat.le_of_mul_le_mul_right _ hl
    nlinarith only [h3]
  apply Nat.le_of_mul_le_mul_right _ hp
  change 64 * B.card * M ≤ N*M
  nlinarith only [Nat.mul_le_mul_left B.card h,h4]

theorem test_complete (hι : Function.Injective ι) (S : Finset X) (k : ℕ)
    (h : 64 * 2 ^ k ≤ S.card) : Test ι S k := by
  let B := fun y : Bits k => univ.filter fun g : Aff k a => ¬ ∃ x ∈ S, g.apply (ι x) = y
  have small (y : Bits k) : 64*(B y).card ≤ Fintype.card (Aff k a) := by
    apply missed_fraction S (fun g : Aff k a => fun x => g.apply (ι x) = y) (2^k)
      (by positivity) h (fun x => affine_hit k a (ι x) y)
    intro x x' ne
    simpa only [two_mul,pow_add] using affine_pair k a _ _ (hι.ne ne) y
  let bad := univ.biUnion (fun y => manyIn (B y) (k+1))
  let N := Fintype.card (Aff k a) ^ (2*(k+1))
  have bnd : 16^(k+1)*bad.card ≤ 2^k*N := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum (fun y _ => manyIn_64 _ (k+1) (small y))).trans
    rw [sum_const, smul_eq_mul,card_univ,card_bits]
  have less : bad.card < N := by
    have pos : 0 < N := pow_pos Fintype.card_pos _
    apply Nat.lt_of_mul_lt_mul_left (bnd.trans_lt _)
    apply Nat.mul_lt_mul_of_pos_right _ pos
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 16) k).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < (16:ℕ)) (Nat.lt_succ_self k))
  have ex : ∃ hs, hs ∉ bad := by
    by_contra! hf
    have hu := card_le_card (show univ ⊆ bad from fun x _ => hf x)
    rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hu
    exact less.not_le hu
  obtain ⟨hs,hhs⟩ := ex
  refine ⟨hs,fun y => ?_⟩
  have hm : hs ∉ manyIn (B y) (k+1) :=
    fun hin => hhs (mem_biUnion.mpr ⟨y,mem_univ y,hin⟩)
  simp only [manyIn,B,mem_filter,mem_univ,true_and,not_le] at hm
  have he := filter_card_add_filter_neg_card_eq_card (s := univ)
    (fun i => ∃ x ∈ S, (hs i).apply (ι x) = y)
  rw [card_univ,Fintype.card_fin] at he
  unfold binHits
  omega

/-- Half the largest passing power of two, or zero for the empty set. -/
noncomputable def estimate (S : Finset X) : ℝ :=
  if S.Nonempty then (2 : ℝ) ^ (Nat.findGreatest (Test ι S) a) / 2 else 0

lemma test_zero {S : Finset X} (hne : S.Nonempty) : Test ι S 0 := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨fun _ => (0,0),fun y => ?_⟩
  apply card_pos.mpr
  exact ⟨0,mem_filter.mpr ⟨mem_univ _,x,hx,funext (fun i => Fin.elim0 i)⟩⟩

theorem estimate_le (S : Finset X) : estimate ι S ≤ S.card := by
  rw [estimate]
  split
  · rename_i he
    have u := test_sound ι S _ (Nat.findGreatest_spec (Nat.zero_le a) (test_zero ι he))
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
    exact_mod_cast u
  · positivity

theorem estimate_ge (hι : Function.Injective ι) (S : Finset X) :
    (S.card : ℝ) ≤ 256 * estimate ι S := by
  rw [estimate]
  split
  · let k := Nat.findGreatest (Test ι S) a
    have he : S.card ≤ 128 * 2^k := by
      by_cases hk : k < a
      · have h := Nat.findGreatest_is_greatest (show k < k+1 by omega) hk
        have := mt (test_complete ι hι S (k+1)) h
        rw [pow_succ] at this
        omega
      · have ht := (card_le_univ S).trans (Fintype.card_le_of_injective ι hι)
        rw [card_bits] at ht
        have := ht.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hk))
        omega
    have hu : (S.card:ℝ) ≤ 128*(2:ℝ)^k := by exact_mod_cast he
    change _ ≤ 256 * ((2:ℝ)^k / 2)
    linarith
  · rename_i hn
    simp [not_nonempty_iff_eq_empty.mp hn]

end Om
