import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- R32. H is the set of already used cells. Each member of F is a retained
   support. Only its size matters, so arbitrary spurious sets are permitted. -/
namespace FreshCover
noncomputable section
open Finset

variable {E : Type} [Fintype E] [DecidableEq E]
abbrev Family (E : Type) := Finset (Finset E)

def hits (H : Finset E) (F : Family E) (e : E) :=
  (F.filter fun U => e ∈ U \ H).card

def skip (F : Family E) (e : E) : Family E := F.filter fun U => e ∉ U
def rest (F : Family E) (G : Finset E) : Family E :=
  F.filter fun U => Disjoint U G

def Dense (r : ℕ) (H : Finset E) (F : Family E) :=
  ∀ U ∈ F, Fintype.card E ≤ r * (U \ H).card

theorem double_count (H : Finset E) (F : Family E) :
    ∑ e : E, hits H F e = ∑ U ∈ F, (U \ H).card := by
  calc
    _ = ∑ e : E, ∑ U ∈ F, if e ∈ U \ H then 1 else (0:ℕ) := by
      simp only [hits, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
      simp

omit [Fintype E] in
theorem rest_insert (F : Family E) (G : Finset E) (e : E) :
    rest F (insert e G) = rest (skip F e) G := by
  ext U
  simp [rest,skip,disjoint_insert_right,and_assoc]

variable [Nonempty E]

def best (H : Finset E) (F : Family E) : E :=
  Classical.choose (univ.exists_max_image (hits H F) univ_nonempty)

theorem best_spec (H : Finset E) (F : Family E) (e : E) :
    hits H F e ≤ hits H F (best H F) :=
  (Classical.choose_spec (univ.exists_max_image (hits H F) univ_nonempty)).2 e (mem_univ _)

theorem covered {r : ℕ} {H : Finset E} {F : Family E} (hd : Dense r H F) :
    F.card ≤ r * hits H F (best H F) := by
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := E))
  calc
    Fintype.card E * F.card = ∑ _ ∈ F, Fintype.card E := by simp [mul_comm]
    _ ≤ ∑ U ∈ F, r * (U \ H).card := sum_le_sum hd
    _ = r * ∑ e : E, hits H F e := by rw [← mul_sum, double_count]
    _ ≤ r * ∑ _ : E, hits H F (best H F) :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun e _ => best_spec H F e))
    _ = _ := by simp [mul_left_comm]

theorem fresh {r : ℕ} {H : Finset E} {F : Family E} (hd : Dense r H F)
    (hf : F.Nonempty) : best H F ∉ H := by
  intro he
  have h : hits H F (best H F) = 0 := by simp [hits,he]
  have b := covered hd
  rw [h,mul_zero] at b
  exact (not_le.mpr (card_pos.mpr hf)) b

theorem shrink {r : ℕ} {H : Finset E} {F : Family E} (hd : Dense r H F)
    (hr : 0 < r) (hf : F.Nonempty) :
    r * (skip F (best H F)).card ≤ (r-1) * F.card := by
  have he := fresh hd hf
  have ha : hits H F (best H F) + (skip F (best H F)).card = F.card := by
    simp only [hits,skip,mem_sdiff,he,not_false_eq_true,and_true]
    exact filter_card_add_filter_neg_card_eq_card (fun U => best H F ∈ U)
  have hb := covered hd
  have hc : r*hits H F (best H F) + r*(skip F (best H F)).card = r*F.card := by
    rw [← mul_add,ha]
  have hd' : (r-1)*F.card + F.card = r*F.card := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  omega

def greedy (H : Finset E) (F : Family E) : ℕ → Finset E
  | 0 => ∅
  | k+1 => if F.Nonempty then insert (best H F) (greedy H (skip F (best H F)) k) else ∅

theorem greedy_bound {r : ℕ} (hr : 0 < r) {H : Finset E} {F : Family E}
    (hd : Dense r H F) (k : ℕ) :
    Disjoint H (greedy H F k) ∧ (greedy H F k).card ≤ k ∧
    r^k * (rest F (greedy H F k)).card ≤ (r-1)^k * F.card := by
  induction k generalizing F with
  | zero => simp [greedy,rest]
  | succ k ih =>
    by_cases hf : F.Nonempty
    · let e := best H F
      have ds : Dense r H (skip F e) := fun U hU => hd U (mem_filter.mp hU).1
      obtain ⟨ha,hb,hc⟩ := ih ds
      rw [greedy, if_pos hf, rest_insert]
      refine ⟨disjoint_insert_right.mpr ⟨fresh hd hf, ha⟩, ?_, ?_⟩
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right hb 1)
      · have step : r * (skip F e).card ≤ (r-1) * F.card := shrink hd hr hf
        calc
          _ = r * (r^k * (rest (skip F e) (greedy H (skip F e) k)).card) := by
            rw [pow_succ',mul_assoc]
          _ ≤ r * ((r-1)^k * (skip F e).card) := Nat.mul_le_mul_left _ hc
          _ = (r-1)^k * (r * (skip F e).card) := mul_left_comm _ _ _
          _ ≤ (r-1)^k * ((r-1) * F.card) := Nat.mul_le_mul_left _ step
          _ = _ := by rw [pow_succ,mul_assoc]
    · rw [not_nonempty_iff_eq_empty.mp hf]
      simp [greedy,rest]

theorem hit_all {r k : ℕ} (hr : 0 < r) {H : Finset E} {F : Family E}
    (hd : Dense r H F) (hs : (r-1)^k * F.card < r^k) :
    Disjoint H (greedy H F k) ∧ (greedy H F k).card ≤ k ∧
      ∀ U ∈ F, (U ∩ greedy H F k).Nonempty := by
  obtain ⟨ha,hb,hc⟩ := greedy_bound hr hd k
  refine ⟨ha,hb,?_⟩
  intro U hu
  by_contra hn
  have hm : U ∈ rest F (greedy H F k) :=
    mem_filter.mpr ⟨hu,disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)⟩
  exact not_le.mpr (lt_of_le_of_lt hc hs)
    (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨U,hm⟩))

omit [Nonempty E] in
omit [Nonempty E] in
theorem dense_grid {s q : ℕ} {H : Finset E} {F : Family E}
    (hg : Fintype.card E = q^2) (hq : 2*s ≤ q) (hh : 2*H.card ≤ q)
    (hf : ∀ U ∈ F, q^2 ≤ 2*s*U.card) : Dense (4*s) H F := by
  intro U hu
  have hu' : U.card ≤ (U \ H).card + H.card := by
    rw [card_sdiff_add_card]
    exact card_le_card subset_union_left
  rw [hg]
  have he : 4*s*H.card ≤ q^2 := by
    nlinarith only [Nat.mul_le_mul hq hh]
  nlinarith only [he,hf U hu,Nat.mul_le_mul_left (4*s) hu']

theorem grid_cover {s q : ℕ} {H : Finset E} {F : Family E} (hs : 0 < s)
    (hg : Fintype.card E = q^2) (hq : 2*s ≤ q) (hh : 2*H.card ≤ q)
    (hf : ∀ U ∈ F, q^2 ≤ 2*s*U.card)
    (hb : (4*s-1)^(s^2) * F.card < (4*s)^(s^2)) :
    Disjoint H (greedy H F (s^2)) ∧ (greedy H F (s^2)).card ≤ s^2 ∧
      ∀ U ∈ F, (U ∩ greedy H F (s^2)).Nonempty :=
  hit_all (by omega : 0 < 4*s) (dense_grid hg hq hh hf) hb

theorem binomial_lower (a n : ℕ) :
    a^(n+1) + (n+1)*a^n ≤ (a+1)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+1) (n+1)]
    refine le_trans ?_ (Nat.mul_le_mul_right (a+1) ih)
    simp only [pow_succ]
    nlinarith [Nat.zero_le ((n+1)*a^n)]

theorem half_block (a : ℕ) : 2*a^(a+1) ≤ (a+1)^(a+1) := by
  apply le_trans _ (binomial_lower a a)
  rw [pow_succ]
  nlinarith [Nat.zero_le (a^a)]

/-- Fewer than 2^(s/4) distinct retained supports always fit the cap. -/
theorem budget {s m : ℕ} (hs : 0 < s) (hm : m < 2^(s/4)) :
    (4*s-1)^(s^2)*m < (4*s)^(s^2) := by
  let r := 4*s
  let a := r-1
  have hr : a+1 = r := by dsimp [a,r]; omega
  have ha : 0 < a := by dsimp [a,r]; omega
  have hb := half_block a
  rw [hr] at hb
  have hw : r*(s/4) ≤ s^2 := by
    dsimp [r]
    nlinarith only [Nat.mul_le_mul_left s (Nat.mul_div_le s 4)]
  have hpow : 2^(s/4) * a^(r*(s/4)) ≤ r^(r*(s/4)) := by
    simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left hb (s/4)
  let z := s^2-r*(s/4)
  have he : s^2 = r*(s/4)+z := (Nat.add_sub_of_le hw).symm
  change a^(s^2) * m < r^(s^2)
  rw [mul_comm]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (pow_pos ha _))
  rw [he,pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul hpow (Nat.pow_le_pow_left (by omega) z)

end
end FreshCover
