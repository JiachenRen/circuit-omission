import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- R39 §2.2, equations (6)–(8). Words are functions `U → A` on a finite index set `U`
   with a finite alphabet `A`. A set `S` of words carries the weight
   `wt s S v = ∑_{z ∈ S} s^(m − dist v z)` with `m = |U|`. At each coordinate `i` a
   list `lst i` of `L` symbols is chosen by largest estimated weight of the completion
   `update v i a`, where estimates satisfy `wt/256 ≤ E ≤ wt` on `S` and `E ≤ wt`
   everywhere. The main theorem bounds the number of coordinates at which the true
   symbol `v i` is missing from the list. -/
namespace WeightedPredictor
open Finset

variable {U A : Type} [Fintype U] [DecidableEq U] [DecidableEq A]
set_option linter.unusedSectionVars false

/-- Hamming distance. -/
def dist (v z : U → A) : ℕ := (univ.filter (fun i => v i ≠ z i)).card

lemma dist_le_card (v z : U → A) : dist v z ≤ Fintype.card U := by
  unfold dist; exact card_le_univ _

lemma dist_self (v : U → A) : dist v v = 0 := by
  unfold dist; simp

lemma filter_update_erase (v z : U → A) (i : U) (a : A) :
    (univ.filter (fun j => Function.update v i a j ≠ z j)).erase i
      = (univ.filter (fun j => v j ≠ z j)).erase i := by
  ext j
  simp only [mem_erase, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hj, h⟩; exact ⟨hj, by rwa [Function.update_noteq hj] at h⟩
  · rintro ⟨hj, h⟩; exact ⟨hj, by rwa [Function.update_noteq hj]⟩

lemma card_filter_erase (P : U → Prop) [DecidablePred P] (i : U) :
    (univ.filter P).card = ((univ.filter P).erase i).card + (if P i then 1 else 0) := by
  by_cases h : P i
  · rw [if_pos h, card_erase_of_mem (mem_filter.mpr ⟨mem_univ i, h⟩)]
    have : 1 ≤ (univ.filter P).card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩
    omega
  · rw [if_neg h, erase_eq_of_not_mem (by simp [h]), add_zero]

/-- Updating one coordinate changes the distance by the two indicator terms. -/
lemma dist_update (v z : U → A) (i : U) (a : A) :
    dist (Function.update v i a) z + (if v i ≠ z i then 1 else 0)
      = dist v z + (if a ≠ z i then 1 else 0) := by
  unfold dist
  rw [card_filter_erase (fun j => Function.update v i a j ≠ z j) i,
      card_filter_erase (fun j => v j ≠ z j) i, filter_update_erase]
  simp only [Function.update_same]
  ring

lemma dist_update_same (v z : U → A) (i : U) (a : A) (h : z i = v i) (ha : a ≠ v i) :
    dist (Function.update v i a) z = dist v z + 1 := by
  have := dist_update v z i a
  rw [if_neg (by rw [h]; exact fun hh => hh rfl), if_pos (by rw [h]; exact ha)] at this
  omega

lemma dist_update_hit (v z : U → A) (i : U) (h : z i ≠ v i) :
    dist (Function.update v i (z i)) z + 1 = dist v z := by
  have := dist_update v z i (z i)
  rw [if_pos (Ne.symm h), if_neg (fun hh => hh rfl)] at this
  omega

lemma dist_update_other (v z : U → A) (i : U) (a : A) (h : z i ≠ v i) (ha : a ≠ z i) :
    dist (Function.update v i a) z = dist v z := by
  have := dist_update v z i a
  rw [if_pos (Ne.symm h), if_pos ha] at this
  omega

lemma dist_lt_card (v z : U → A) (i : U) (h : z i = v i) : dist v z < Fintype.card U := by
  unfold dist
  have hsub : univ.filter (fun j => v j ≠ z j) ⊆ univ.erase i := by
    intro j hj
    rw [mem_filter] at hj
    rw [mem_erase]
    exact ⟨fun hji => hj.2 (by rw [hji, h]), mem_univ j⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ i), card_univ] at h1
  have h2 : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

/-- The distance-weighted mass of `S` around `v`. -/
def wt (s : ℝ) (S : Finset (U → A)) (v : U → A) : ℝ :=
  ∑ z ∈ S, s ^ (Fintype.card U - dist v z)

lemma wt_nonneg (s : ℝ) (hs : 0 ≤ s) (S : Finset (U → A)) (v : U → A) : 0 ≤ wt s S v := by
  unfold wt; exact sum_nonneg (fun _ _ => pow_nonneg hs _)

lemma pow_le_wt (s : ℝ) (hs : 0 ≤ s) (S : Finset (U → A)) (v : U → A) (hv : v ∈ S) :
    s ^ Fintype.card U ≤ wt s S v := by
  unfold wt
  have := single_le_sum (f := fun z => s ^ (Fintype.card U - dist v z))
    (fun z _ => pow_nonneg hs _) hv
  simpa [dist_self] using this

/-- One coordinate, one word `z`: the exchange bound. -/
lemma inner_bound (s : ℝ) (hs : 1 ≤ s) (z v : U → A) (i : U) (lst : Finset A) (L : ℕ)
    (hL : lst.card ≤ L) :
    s * ∑ a ∈ lst.erase (v i), s ^ (Fintype.card U - dist (Function.update v i a) z)
      ≤ L * s ^ (Fintype.card U - dist v z)
        + (if v i ≠ z i then s * (s + L) * s ^ (Fintype.card U - dist v z) else 0) := by
  set m := Fintype.card U
  have hs0 : 0 ≤ s := by linarith
  have hcard : ((lst.erase (v i)).card : ℝ) ≤ L := by
    exact_mod_cast (card_erase_le).trans hL
  by_cases h : v i = z i
  · -- every listed alternative moves one step further from z
    rw [if_neg (fun hh => hh h), add_zero]
    have hd : dist v z < m := dist_lt_card v z i h.symm
    have hterm : ∀ a ∈ lst.erase (v i),
        s * s ^ (m - dist (Function.update v i a) z) = s ^ (m - dist v z) := by
      intro a ha
      rw [dist_update_same v z i a h.symm (ne_of_mem_erase ha)]
      have : m - dist v z = m - (dist v z + 1) + 1 := by omega
      rw [this, pow_succ, mul_comm]
    rw [mul_sum, sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (pow_nonneg hs0 _)
  · rw [if_pos h]
    have hd1 := dist_update_hit v z i (Ne.symm h)
    have hdm := dist_le_card v z
    have hterm : ∀ a ∈ lst.erase (v i),
        s ^ (m - dist (Function.update v i a) z)
          = s ^ (m - dist v z) * (1 + if a = z i then s - 1 else 0) := by
      intro a _
      by_cases haz : a = z i
      · rw [if_pos haz, haz]
        have : m - dist (Function.update v i (z i)) z = m - dist v z + 1 := by omega
        rw [this, pow_succ]; ring
      · rw [if_neg haz, dist_update_other v z i a (Ne.symm h) haz]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
        sum_ite_eq']
    have hbr : (if z i ∈ lst.erase (v i) then s - 1 else 0) ≤ s := by
      split_ifs <;> linarith
    have hpos : 0 ≤ s ^ (m - dist v z) := pow_nonneg hs0 _
    have h1 : s ^ (m - dist v z) * ((lst.erase (v i)).card + if z i ∈ lst.erase (v i) then s - 1 else 0)
        ≤ s ^ (m - dist v z) * (L + s) := by
      apply mul_le_mul_of_nonneg_left _ hpos
      linarith
    have h2 : s * (s ^ (m - dist v z) * (L + s)) ≤ s * (s + L) * s ^ (m - dist v z) := by
      apply le_of_eq; ring
    have h3 : 0 ≤ (L : ℝ) * s ^ (m - dist v z) := by positivity
    calc s * (s ^ (m - dist v z) * ((lst.erase (v i)).card + if z i ∈ lst.erase (v i) then s - 1 else 0))
        ≤ s * (s ^ (m - dist v z) * (L + s)) := mul_le_mul_of_nonneg_left h1 hs0
      _ ≤ s * (s + L) * s ^ (m - dist v z) := h2
      _ ≤ L * s ^ (m - dist v z) + s * (s + L) * s ^ (m - dist v z) := by linarith

/-- Summing the exchange bound over coordinates for one word `z`. -/
lemma word_bound (s : ℝ) (hs : 1 ≤ s) (z v : U → A) (lst : U → Finset A) (L : ℕ)
    (hL : ∀ i, (lst i).card ≤ L) :
    s * ∑ i, ∑ a ∈ (lst i).erase (v i), s ^ (Fintype.card U - dist (Function.update v i a) z)
      ≤ Fintype.card U * L * s ^ (Fintype.card U - dist v z)
        + s * (s + L) * s ^ (Fintype.card U - dist v z) * dist v z := by
  rw [mul_sum]
  calc ∑ i, s * ∑ a ∈ (lst i).erase (v i), s ^ (Fintype.card U - dist (Function.update v i a) z)
      ≤ ∑ i, (L * s ^ (Fintype.card U - dist v z)
          + (if v i ≠ z i then s * (s + L) * s ^ (Fintype.card U - dist v z) else 0)) :=
        sum_le_sum (fun i _ => inner_bound s hs z v i (lst i) L (hL i))
    _ = Fintype.card U * L * s ^ (Fintype.card U - dist v z)
        + s * (s + L) * s ^ (Fintype.card U - dist v z) * dist v z := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero,
            sum_const, nsmul_eq_mul]
        unfold dist
        ring

/-- **Exchange bound (upper half of (8)).** -/
theorem exchange (s : ℝ) (hs : 1 ≤ s) (S : Finset (U → A)) (v : U → A) (lst : U → Finset A)
    (L : ℕ) (hL : ∀ i, (lst i).card ≤ L) :
    s * ∑ i, ∑ a ∈ (lst i).erase (v i), wt s S (Function.update v i a)
      ≤ Fintype.card U * L * wt s S v
        + s * (s + L) * ∑ z ∈ S, s ^ (Fintype.card U - dist v z) * dist v z := by
  unfold wt
  have hswap : ∑ i, ∑ a ∈ (lst i).erase (v i), ∑ z ∈ S, s ^ (Fintype.card U - dist (Function.update v i a) z)
      = ∑ z ∈ S, ∑ i, ∑ a ∈ (lst i).erase (v i), s ^ (Fintype.card U - dist (Function.update v i a) z) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [hswap, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have := word_bound s hs z v lst L hL
  linarith

/-- **Lower half of (8).** Every missed coordinate carries `L` alternatives of true weight at
    least `wt v / 256`. -/
theorem miss_lower (s : ℝ) (hs : 0 ≤ s) (S : Finset (U → A)) (v : U → A)
    (E : (U → A) → ℝ) (lst : U → Finset A) (L : ℕ) (hcard : ∀ i, (lst i).card = L)
    (hE_le : ∀ x, E x ≤ wt s S x) (hE_ge : wt s S v / 256 ≤ E v)
    (htop : ∀ i, ∀ a ∈ lst i, ∀ b, b ∉ lst i →
      E (Function.update v i b) ≤ E (Function.update v i a)) :
    ((univ.filter (fun i => v i ∉ lst i)).card : ℝ) * L * (wt s S v / 256)
      ≤ ∑ i, ∑ a ∈ (lst i).erase (v i), wt s S (Function.update v i a) := by
  have hpt : ∀ i ∈ univ.filter (fun i => v i ∉ lst i),
      (L : ℝ) * (wt s S v / 256) ≤ ∑ a ∈ (lst i).erase (v i), wt s S (Function.update v i a) := by
    intro i hi
    rw [mem_filter] at hi
    rw [erase_eq_of_not_mem hi.2, ← hcard i]
    have : ∀ a ∈ lst i, wt s S v / 256 ≤ wt s S (Function.update v i a) := by
      intro a ha
      have h1 := htop i a ha (v i) hi.2
      rw [Function.update_eq_self] at h1
      exact hE_ge.trans (h1.trans (hE_le _))
    have := sum_le_sum this
    rw [sum_const, nsmul_eq_mul] at this
    exact this
  calc ((univ.filter (fun i => v i ∉ lst i)).card : ℝ) * L * (wt s S v / 256)
      = ∑ _i ∈ univ.filter (fun i => v i ∉ lst i), (L : ℝ) * (wt s S v / 256) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ univ.filter (fun i => v i ∉ lst i),
          ∑ a ∈ (lst i).erase (v i), wt s S (Function.update v i a) := sum_le_sum hpt
    _ ≤ ∑ i, ∑ a ∈ (lst i).erase (v i), wt s S (Function.update v i a) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        exact sum_nonneg (fun a _ => wt_nonneg s hs S _)

/-- **Tail bound (7).** Words far from `v` carry little weight. -/
theorem tail (s : ℝ) (hs : 1 ≤ s) (S : Finset (U → A)) (v : U → A) (t : ℕ) :
    ∑ z ∈ S, s ^ (Fintype.card U - dist v z) * dist v z
      ≤ t * wt s S v + Fintype.card U * S.card * s ^ (Fintype.card U - t) := by
  have hs0 : 0 ≤ s := by linarith
  have hterm : ∀ z ∈ S, s ^ (Fintype.card U - dist v z) * (dist v z : ℝ)
      ≤ t * s ^ (Fintype.card U - dist v z) + Fintype.card U * s ^ (Fintype.card U - t) := by
    intro z _
    have hdm := dist_le_card v z
    by_cases h : dist v z < t
    · have h1 : s ^ (Fintype.card U - dist v z) * (dist v z : ℝ)
          ≤ t * s ^ (Fintype.card U - dist v z) := by
        rw [mul_comm]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs0 _)
        exact_mod_cast h.le
      have h2 : 0 ≤ (Fintype.card U : ℝ) * s ^ (Fintype.card U - t) := by positivity
      linarith
    · push_neg at h
      have h1 : s ^ (Fintype.card U - dist v z) ≤ s ^ (Fintype.card U - t) :=
        pow_le_pow_right hs (by omega)
      have h2 : s ^ (Fintype.card U - dist v z) * (dist v z : ℝ)
          ≤ (Fintype.card U : ℝ) * s ^ (Fintype.card U - t) := by
        rw [mul_comm]
        apply mul_le_mul _ h1 (pow_nonneg hs0 _) (by positivity)
        exact_mod_cast hdm
      have h3 : 0 ≤ (t : ℝ) * s ^ (Fintype.card U - dist v z) := by positivity
      linarith
  calc ∑ z ∈ S, s ^ (Fintype.card U - dist v z) * (dist v z : ℝ)
      ≤ ∑ z ∈ S, (t * s ^ (Fintype.card U - dist v z)
          + Fintype.card U * s ^ (Fintype.card U - t)) := sum_le_sum hterm
    _ = t * wt s S v + Fintype.card U * S.card * s ^ (Fintype.card U - t) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        unfold wt
        ring

/-- The real arithmetic closing the argument at the record's parameters. -/
lemma final_arith (X m t s w : ℝ) (hs : 4096 ≤ s) (hm : 8192 ≤ m) (ht : 8192 * t ≤ 2 * m)
    (hw : 0 < w)
    (key : s * (X * s ^ 2 * (w / 256)) ≤ m * s ^ 2 * w + s * (s + s ^ 2) * (t * w + m * w / 8192)) :
    4 * X < m := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have h1 : s ^ 2 * w * (s * X / 256) ≤ s ^ 2 * w * (m + (1 + s) * (t + m / 8192)) := by
    calc s ^ 2 * w * (s * X / 256) = s * (X * s ^ 2 * (w / 256)) := by ring
      _ ≤ m * s ^ 2 * w + s * (s + s ^ 2) * (t * w + m * w / 8192) := key
      _ = s ^ 2 * w * (m + (1 + s) * (t + m / 8192)) := by ring
  have h2 : s * X / 256 ≤ m + (1 + s) * (t + m / 8192) :=
    le_of_mul_le_mul_left h1 (by positivity)
  by_contra hcon
  push_neg at hcon
  have hu : t + m / 8192 ≤ 3 * m / 8192 := by linarith
  have hA := mul_le_mul_of_nonneg_left hcon hs0
  have hB := mul_le_mul_of_nonneg_left hu (by linarith : (0 : ℝ) ≤ 1 + s)
  have hC := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ m)
  nlinarith [hA, hB, hC, h2]

/-- **Main theorem (R39 §2.2).** At the record's parameters `L = s²`, `s ≥ 4096`, `m ≥ 8192`
    and `|S| · s^{m−t} · 8192 ≤ s^m` with `t = ⌊m/8192⌋ + 1`, fewer than a quarter of the
    coordinates miss the true symbol. -/
theorem miss_small (s : ℕ) (hs : 4096 ≤ s) (S : Finset (U → A)) (v : U → A) (hv : v ∈ S)
    (E : (U → A) → ℝ) (lst : U → Finset A) (hcard : ∀ i, (lst i).card = s ^ 2)
    (hm : 8192 ≤ Fintype.card U)
    (hS : (S.card : ℝ) * (s : ℝ) ^ (Fintype.card U - (Fintype.card U / 8192 + 1)) * 8192
            ≤ (s : ℝ) ^ Fintype.card U)
    (hE_le : ∀ x, E x ≤ wt s S x) (hE_ge : wt s S v / 256 ≤ E v)
    (htop : ∀ i, ∀ a ∈ lst i, ∀ b, b ∉ lst i →
      E (Function.update v i b) ≤ E (Function.update v i a)) :
    4 * (univ.filter (fun i => v i ∉ lst i)).card < Fintype.card U := by
  set m := Fintype.card U
  set t := m / 8192 + 1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hw : (s : ℝ) ^ m ≤ wt s S v := pow_le_wt s hs0 S v hv
  have hwpos : 0 < wt s S v := lt_of_lt_of_le (by positivity) hw
  have hA := miss_lower (s : ℝ) hs0 S v E lst (s ^ 2) hcard hE_le hE_ge htop
  have hB := exchange (s : ℝ) hs1 S v lst (s ^ 2) (fun i => (hcard i).le)
  have hC := tail (s : ℝ) hs1 S v t
  have hD : (m : ℝ) * S.card * (s : ℝ) ^ (m - t) ≤ m * wt s S v / 8192 := by
    have : (S.card : ℝ) * (s : ℝ) ^ (m - t) ≤ wt s S v / 8192 := by linarith
    have hm0 : (0 : ℝ) ≤ m := by positivity
    calc (m : ℝ) * S.card * (s : ℝ) ^ (m - t) = m * (S.card * (s : ℝ) ^ (m - t)) := by ring
      _ ≤ m * (wt s S v / 8192) := mul_le_mul_of_nonneg_left this hm0
      _ = m * wt s S v / 8192 := by ring
  have ht : 8192 * (t : ℝ) ≤ 2 * m := by
    have : 8192 * t ≤ 2 * m := by
      have := Nat.mul_div_le m 8192
      omega
    exact_mod_cast this
  have hX0 : (0 : ℝ) ≤ (univ.filter (fun i => v i ∉ lst i)).card := by positivity
  have key : (s : ℝ) * (((univ.filter (fun i => v i ∉ lst i)).card : ℝ) * (s : ℝ) ^ 2 * (wt s S v / 256))
      ≤ m * (s : ℝ) ^ 2 * wt s S v + s * (s + (s : ℝ) ^ 2) * (t * wt s S v + m * wt s S v / 8192) := by
    have hpush : ((s ^ 2 : ℕ) : ℝ) = (s : ℝ) ^ 2 := by push_cast; rfl
    rw [hpush] at hA hB
    have hA' := mul_le_mul_of_nonneg_left hA hs0
    have h3 : (s : ℝ) * (s + (s : ℝ) ^ 2) * ∑ z ∈ S, (s : ℝ) ^ (m - dist v z) * dist v z
        ≤ s * (s + (s : ℝ) ^ 2) * (t * wt s S v + m * wt s S v / 8192) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have := final_arith _ m t s (wt s S v) (by exact_mod_cast hs) (by exact_mod_cast hm) ht
    hwpos key
  exact_mod_cast this

end WeightedPredictor
