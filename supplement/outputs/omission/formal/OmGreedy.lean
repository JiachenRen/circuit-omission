import FreshCover
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/- R40: greedy hitting with approximate counts over an indexed family of supports. -/
namespace Om
open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {E I : Type} [Fintype E] [DecidableEq E] [Nonempty E] (supp : I → Finset E) (H : Finset E)

/-- Number of family members containing a fresh copy of `e`, with multiplicity. -/
noncomputable def hitsI (F : Finset I) (e : E) : ℕ := (F.filter fun ι => e ∈ supp ι \ H).card

def DenseI (r : ℕ) (F : Finset I) : Prop := ∀ ι ∈ F, Fintype.card E ≤ r * (supp ι \ H).card

/-- `est` approximates the hit counts within a factor 256 for every current family. -/
def Approx (est : Finset I → E → ℝ) : Prop :=
  ∀ F e, (hitsI supp H F e : ℝ) / 256 ≤ est F e ∧ est F e ≤ hitsI supp H F e

/-- One left-to-right scan, retaining the incumbent on ties. -/
noncomputable def scanBest (f : E → ℝ) : List E → E → E
  | [],u => u
  | v::vs,u => scanBest f vs (if f u < f v then v else u)

lemma scanBest_le (f : E → ℝ) (l : List E) (u : E) :
    ∀ v ∈ u :: l, f v ≤ f (scanBest f l u) := by
  induction l generalizing u with
  | nil => simp [scanBest]
  | cons v vs ih =>
    intro x h
    let w := if f u < f v then v else u
    have hu : f u ≤ f w ∧ f v ≤ f w := by
      dsimp [w]
      split <;> constructor <;> linarith
    have hw := ih w w (by simp)
    rw [scanBest]
    rcases List.mem_cons.mp h with rfl|h
    · exact hu.1.trans hw
    rcases List.mem_cons.mp h with rfl|h
    · exact hu.2.trans hw
    · exact ih w x (by simp [h])

noncomputable def winner (f : E → ℝ) : E :=
  scanBest f univ.toList ((Fintype.equivFin E).symm ⟨0,Fintype.card_pos⟩)

noncomputable def pick (est : Finset I → E → ℝ) (F : Finset I) : E := winner (est F)

noncomputable def greedyA (est : Finset I → E → ℝ) : Finset I → ℕ → Finset E
  | _, 0 => ∅
  | F, k + 1 => if F.Nonempty then
      insert (pick est F) (greedyA est (F.filter fun ι => pick est F ∉ supp ι) k) else ∅

theorem greedyA_hits {r k : ℕ} (hr : 0 < r) {est : Finset I → E → ℝ} (hA : Approx supp H est)
    {F : Finset I} (hd : DenseI supp H r F)
    (hs : (256 * r - 1) ^ k * F.card < (256 * r) ^ k) :
    Disjoint H (greedyA supp est F k) ∧ (greedyA supp est F k).card ≤ k ∧
      ∀ ι ∈ F, (supp ι ∩ greedyA supp est F k).Nonempty := by
  induction k generalizing F with
  | zero =>
    have : F = ∅ := card_eq_zero.mp (by simpa using hs)
    simp [greedyA, this]
  | succ k ih =>
    rw [greedyA]
    split
    · rename_i hf
      let e := pick est F
      let R := 256 * r
      have hbest (u : E) : hitsI supp H F u ≤ 256 * hitsI supp H F e := by
        have hx : est F u ≤ est F e := scanBest_le _ _ _ _ (by simp)
        have hy := (hA F u).1.trans (hx.trans (hA F e).2)
        exact_mod_cast (show (hitsI supp H F u : ℝ) ≤ 256 * hitsI supp H F e by linarith)
      have hcnt : ∑ u : E, hitsI supp H F u = ∑ i ∈ F, (supp i \ H).card := by
        unfold hitsI
        simp only [card_filter]
        rw [sum_comm]
        simp only [← sum_filter, sum_const, smul_eq_mul, mul_one]
        simp
      have hb : F.card ≤ R * hitsI supp H F e := by
        apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := E))
        calc
          _ = ∑ _ ∈ F, Fintype.card E := by simp [mul_comm]
          _ ≤ ∑ i ∈ F, r * (supp i \ H).card := sum_le_sum hd
          _ = r * ∑ u : E, hitsI supp H F u := by rw [← mul_sum, hcnt]
          _ ≤ r * ∑ _ : E, 256 * hitsI supp H F e :=
            Nat.mul_le_mul_left _ (sum_le_sum (fun u _ => hbest u))
          _ = _ := by simp [R]; ring
      have he : e ∉ H := by
        intro h
        have hz : hitsI supp H F e = 0 := by simp [hitsI,h]
        rw [hz, mul_zero] at hb
        exact not_le.mpr (card_pos.mpr hf) hb
      let F' := F.filter fun i => e ∉ supp i
      have step : R * F'.card ≤ (R - 1) * F.card := by
        have ha : hitsI supp H F e + F'.card = F.card := by
          simp only [F',hitsI,mem_sdiff,he,not_false_eq_true,and_true]
          exact filter_card_add_filter_neg_card_eq_card (fun i => e ∈ supp i)
        have hc : R*hitsI supp H F e + R*F'.card = R*F.card := by rw [← mul_add,ha]
        have hd' : (R-1)*F.card + F.card = R*F.card := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel (by dsimp [R]; omega : 1 ≤ R)]
        omega
      have hnext : (R-1)^k * F'.card < R^k := by
        apply Nat.lt_of_mul_lt_mul_left (a := R)
        calc R * ((R-1)^k * F'.card) = (R-1)^k * (R * F'.card) := mul_left_comm _ _ _
          _ ≤ (R-1)^k * ((R-1)*F.card) := Nat.mul_le_mul_left _ step
          _ = (R-1)^(k+1)*F.card := by rw [pow_succ,mul_assoc]
          _ < R * R^k := by rw [← pow_succ']; exact hs
      obtain ⟨dis,sz,hit⟩ := ih (fun i hi => hd i (mem_filter.mp hi).1) hnext
      refine ⟨disjoint_insert_right.mpr ⟨he,dis⟩,
        (card_insert_le _ _).trans (Nat.add_le_add_right sz 1), ?_⟩
      intro i hi
      by_cases h : e ∈ supp i
      · exact ⟨e,mem_inter.mpr ⟨h,mem_insert_self _ _⟩⟩
      obtain ⟨u,hu⟩ := hit i (mem_filter.mpr ⟨hi,h⟩)
      exact ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,mem_insert_of_mem (mem_inter.mp hu).2⟩⟩
    · rename_i hf
      simp [not_nonempty_iff_eq_empty.mp hf]

theorem denseI_grid {s q : ℕ} {F : Finset I} (hg : Fintype.card E = q ^ 2) (hq : 2 * s ≤ q)
    (hh : 2 * H.card ≤ q) (hf : ∀ ι ∈ F, q ^ 2 ≤ 2 * s * (supp ι).card) :
    DenseI supp H (4 * s) F := by
  intro i hi
  apply FreshCover.dense_grid (F := {supp i}) hg hq hh _ (supp i) (mem_singleton_self _)
  intro U hU
  rw [mem_singleton.mp hU]
  exact hf i hi

theorem budgetA {s m : ℕ} (hs : 0 < s) (hm : m < 2 ^ (s / 1024)) :
    (1024 * s - 1) ^ (s ^ 2) * m < (1024 * s) ^ (s ^ 2) := by
  let r := 1024*s
  let a := r-1
  have hr : a+1 = r := by dsimp [a,r]; omega
  have ha : 0 < a := by dsimp [a,r]; omega
  have hb := FreshCover.half_block a
  rw [hr] at hb
  have hw : r*(s/1024) ≤ s^2 := by
    dsimp [r]
    nlinarith only [Nat.mul_le_mul_left s (Nat.mul_div_le s 1024)]
  have hpow : 2^(s/1024) * a^(r*(s/1024)) ≤ r^(r*(s/1024)) := by
    simpa only [mul_pow, pow_mul] using Nat.pow_le_pow_left hb (s/1024)
  let z := s^2-r*(s/1024)
  have he : s^2 = r*(s/1024)+z := (Nat.add_sub_of_le hw).symm
  change a^(s^2) * m < r^(s^2)
  rw [mul_comm]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm (pow_pos ha _))
  rw [he,pow_add,pow_add,← mul_assoc]
  exact Nat.mul_le_mul hpow (Nat.pow_le_pow_left (by omega) z)

end Om
