import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Finite incidence and fresh-cell argument, R32 in sat-comparability.md. -/
namespace SatGrid
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {X E : Type} (G : X → Finset E)

variable {q s B T : ℕ} {U H : Finset E} {W : Finset X}

/-- Interface to any family of graphs with bounded pairwise agreement. -/
structure Board (U : Finset E) (q s : ℕ) : Prop where
  sub : ∀ x, G x ⊆ U
  size : ∀ x, (G x).card = q
  common : ∀ x y, x ≠ y → (G x ∩ G y).card ≤ s

def load (W : Finset X) (e : E) : ℕ :=
  (W.filter fun x => e ∈ G x).card

def support (U : Finset E) (W : Finset X) : Finset E :=
  U.filter fun e => 0 < load G W e

def Isolated (U : Finset E) (W : Finset X) : Prop :=
  ∃ e ∈ U, load G W e = 1

def cut (W : Finset X) (D : Finset E) : Finset X :=
  W.filter fun x => (G x ∩ D).Nonempty

theorem load_sum (W : Finset X) (e : E) :
    load G W e = ∑ x ∈ W, if e ∈ G x then 1 else 0 := by
  simp [load, sum_boole]

theorem transpose (W : Finset X) (D : Finset E) (f : E → ℕ) :
    ∑ e ∈ D, load G W e * f e = ∑ x ∈ W, ∑ e ∈ D ∩ G x, f e := by
  simp only [load_sum, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun x _ => sum_ite_mem D (G x) f

theorem incidences (W : Finset X) (D : Finset E) :
    ∑ e ∈ D, load G W e = ∑ x ∈ W, (D ∩ G x).card := by
  simpa using transpose G W D (fun _ => 1)

variable {G}

theorem total (c : Board G U q s) (W : Finset X) :
    ∑ e ∈ U, load G W e = W.card * q := by
  rw [incidences]
  exact sum_const_nat fun x _ => by rw [inter_eq_right.mpr (c.sub x), c.size]

theorem energy (c : Board G U q s) (W : Finset X) :
    ∑ e ∈ U, load G W e ^ 2 ≤ W.card * (q + W.card * s) := by
  simp only [sq]
  rw [transpose]
  apply le_trans _ (sum_const_nat (s := W) (f := fun _ => q + W.card * s)
    (fun _ _ => rfl)).le
  refine sum_le_sum fun x hx => ?_
  rw [inter_eq_right.mpr (c.sub x), incidences]
  calc
    _ ≤ ∑ y ∈ W, ((if x = y then q else 0) + s) := by
      refine sum_le_sum fun y _ => ?_
      by_cases h : x = y
      · subst y
        simp [c.size]
      · simpa [h] using c.common x y h
    _ = _ := by rw [sum_add_distrib, sum_ite_eq, if_pos hx, sum_const_nat (fun _ _ => rfl)]

theorem large (c : Board G U q s) (hw : W.Nonempty)
    (hn : ¬Isolated G U W) : q ≤ W.card * s := by
  have a : 2 * (W.card * q) ≤ ∑ e ∈ U, load G W e ^ 2 := by
    rw [← total c W, Finset.mul_sum]
    refine sum_le_sum fun e he => ?_
    have ne : load G W e ≠ 1 := fun h => hn ⟨e, he, h⟩
    by_cases hz : load G W e = 0
    · simp [hz]
    · rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
  have b : W.card * (2*q) ≤ W.card * (q + W.card * s) := by
    rw [show W.card * (2*q) = 2 * (W.card * q) by ring]
    exact a.trans (energy c W)
  have := Nat.le_of_mul_le_mul_left b (card_pos.mpr hw)
  omega

theorem cauchy (c : Board G U q s) (hw : W.Nonempty) (hn : ¬Isolated G U W)
    (hD : H ⊆ U) :
    (∑ e ∈ H, load G W e) ^ 2 ≤ H.card * (2*s*W.card^2) := by
  have h := sum_mul_sq_le_sq_mul_sq H (fun _ => (1:ℕ)) (load G W)
  have h' : ∑ e ∈ H, load G W e ^ 2 ≤ 2*s*W.card^2 := by
    refine (sum_le_sum_of_subset hD).trans ((energy c W).trans ?_)
    have l := Nat.mul_le_mul_left W.card (large c hw hn)
    nlinarith only [l]
  exact (by simpa using h : (∑ e ∈ H, load G W e) ^ 2 ≤
    H.card * ∑ e ∈ H, load G W e ^ 2).trans (Nat.mul_le_mul_left _ h')

theorem dense (c : Board G U q s) (hw : W.Nonempty) (hn : ¬Isolated G U W) :
    q^2 ≤ 2*s*(support G U W).card := by
  have hs : support G U W ⊆ U := filter_subset _ _
  have eq : ∑ e ∈ support G U W, load G W e = W.card * q := by
    rw [← total c W]
    apply sum_subset hs
    intro e he he'
    have nz : ¬0 < load G W e := fun h => he' (mem_filter.mpr ⟨he, h⟩)
    omega
  have h := cauchy c hw hn hs
  rw [eq] at h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (card_pos.mpr hw) 2)
  nlinarith only [h]
theorem terminal (c : Board G U q s) (hw : W.Nonempty) (hH : H ⊆ U)
    (hsize : H.card ≤ q) (ht : 2*s*q < T^2)
    (hits : ∀ x ∈ W, T ≤ (H ∩ G x).card) : Isolated G U W := by
  by_contra hn
  have hlow : W.card * T ≤ ∑ e ∈ H, load G W e := by
    rw [incidences, ← sum_const_nat (s := W) (f := fun _ => T) (fun _ _ => rfl)]
    exact sum_le_sum hits
  have h := (Nat.pow_le_pow_left hlow 2).trans ((cauchy c hw hn hH).trans
    (Nat.mul_le_mul_right _ hsize))
  have bad := Nat.mul_lt_mul_of_pos_right ht (pow_pos (card_pos.mpr hw) 2)
  nlinarith only [h, bad]

/-- True type-2 answers on a chosen cell. -/
def answers (G : X → Finset E) (bits : X → ℕ → Bool) (W : Finset X) (e : E)
    (i : ℕ) : Bool :=
  decide (∃ x ∈ W, e ∈ G x ∧ bits x i = true)

theorem readout (bits : X → ℕ → Bool) (iso : Isolated G U W) :
    ∃ e ∈ U, ∃ x ∈ W, answers G bits W e = bits x := by
  obtain ⟨e, he, hon⟩ := iso
  obtain ⟨x, hx⟩ := card_eq_one.mp hon
  have mem : ∀ y, y ∈ W ∧ e ∈ G y ↔ y = x := by
    intro y
    have m : y ∈ W.filter (fun z => e ∈ G z) ↔ y = x := by rw [hx, mem_singleton]
    exact mem_filter.symm.trans m
  obtain ⟨hw, hg⟩ := (mem x).mpr rfl
  refine ⟨e, he, x, hw, ?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [answers, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hey, hb⟩
    rwa [← (mem y).mp ⟨hy, hey⟩]
  · exact fun h => ⟨x, hw, hg, h⟩

theorem cut_nonempty {D : Finset E} (h : (support G U W ∩ D).Nonempty) :
    (cut G W D).Nonempty := by
  obtain ⟨e, he⟩ := h
  obtain ⟨he, hd⟩ := mem_inter.mp he
  have hp := (mem_filter.mp he).2
  obtain ⟨x, hx⟩ := card_pos.mp hp
  obtain ⟨hw, hg⟩ := mem_filter.mp hx
  exact ⟨x, mem_filter.mpr ⟨hw, e, mem_inter.mpr ⟨hg, hd⟩⟩⟩

theorem cut_hits {D : Finset E} (hdis : Disjoint H D)
    (hits : ∀ x ∈ W, T ≤ (H ∩ G x).card) :
    ∀ x ∈ cut G W D, T+1 ≤ ((H ∪ D) ∩ G x).card := by
  intro x hx
  obtain ⟨hw, e, he⟩ := mem_filter.mp hx
  obtain ⟨hg, hd⟩ := mem_inter.mp he
  have fresh : e ∉ H ∩ G x :=
    fun hm => disjoint_left.mp hdis (mem_inter.mp hm).1 hd
  have sub : insert e (H ∩ G x) ⊆ (H ∪ D) ∩ G x := by
    intro f hf
    rcases mem_insert.mp hf with rfl | h
    · exact mem_inter.mpr ⟨mem_union_right _ hd, hg⟩
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp h).1, (mem_inter.mp h).2⟩
  have bound := card_le_card sub
  rw [card_insert_of_not_mem fresh] at bound
  exact le_trans (Nat.add_le_add_right (hits x hw) 1) bound

/-- A transcript with no singleton cell at any check, including the last.
    The provider may choose arbitrary disjoint groups of the stated budget
    as long as the actual support, when dense, is hit. -/
inductive Miss (G : X → Finset E) (U : Finset E) (q s B : ℕ) :
    ℕ → Finset X → Finset E → Prop
  | stop {W H} (none : ¬ Isolated G U W) : Miss G U q s B 0 W H
  | step {r W H D} (none : ¬ Isolated G U W) (sub : D ⊆ U)
      (fresh : Disjoint H D) (small : D.card ≤ B)
      (hit : q^2 ≤ 2*s*(support G U W).card → (support G U W ∩ D).Nonempty)
      (next : Miss G U q s B r (cut G W D) (H ∪ D)) :
      Miss G U q s B (r+1) W H

theorem no_miss_aux (c : Board G U q s) {r : ℕ} (m : Miss G U q s B r W H) :
    ∀ t : ℕ, W.Nonempty → H ⊆ U → H.card + r*B ≤ q →
    2*s*q < (t+r)^2 → (∀ x ∈ W, t ≤ (H ∩ G x).card) → False := by
  induction m with
  | stop none =>
    intro t hw hsub cap endpt hits
    exact none (terminal c hw hsub (by simpa using cap) (by simpa using endpt) hits)
  | @step r W H D none sub fresh small hit _ ih =>
    intro t hw hsub cap endpt hits
    have next := cut_nonempty (hit (dense c hw none))
    refine ih (t+1) next (union_subset hsub sub) ?_ ?_ (cut_hits fresh hits)
    · have h := card_union_le H D
      rw [Nat.succ_mul] at cap
      omega
    · rw [show t+1+r = t+(r+1) by omega]
      exact endpt

theorem no_miss (c : Board G U q s) (hw : W.Nonempty)
    (cap : T*B ≤ q) (endpt : 2*s*q < T^2) :
    ¬Miss G U q s B T W ∅ := by
  intro m
  exact no_miss_aux c m 0 hw (empty_subset _) (by simpa using cap)
    (by simpa using endpt) (fun _ _ => Nat.zero_le _)

/-- The concrete choice of width and number of rounds in (15). -/
theorem parameters (s q : ℕ) (hs : 2 ≤ s) (hq : 64*s^5 ≤ q) :
    let B := s^2
    let T := q / (2*B)
    2*(T*B) ≤ q ∧ 2*s*q < T^2 := by
  let B := s^2
  let T := q / (2*B)
  have hsp : 0 < s := by omega
  have bpos : 0 < B := pow_pos hsp _
  have bs : B ≤ s^5 := Nat.pow_le_pow_right hsp (by decide : 2 ≤ 5)
  have qp : 0 < q := by omega
  have div := Nat.mod_add_div q (2*B)
  have rem := Nat.mod_lt q (show 0 < 2*B by omega)
  have div' : q % (2*B) + 2*B*T = q := div
  have high : q ≤ 4*B*T := by
    rw [show 4*B*T = 2*(2*B*T) by ring]
    omega
  change 2*(T*B) ≤ q ∧ 2*s*q < T^2
  constructor
  · rw [show 2*(T*B) = 2*B*T by ring]
    omega
  · have h1 : 32*s^5 < q := by omega
    have h2 := Nat.mul_lt_mul_of_pos_right h1 qp
    have h3 := Nat.pow_le_pow_left high 2
    have gap : (4*B)^2 * (2*s*q) < (4*B)^2 * T^2 := by
      dsimp [B] at *
      nlinarith only [h2, h3]
    exact Nat.lt_of_mul_lt_mul_left gap

section PolynomialGraphs
open Polynomial
variable (F : Type) [Field F] {n : ℕ}

def encode (x : Fin n → Bool) : Polynomial F :=
  ∑ i : Fin n, monomial i.val (if x i then (1 : F) else 0)

theorem symbol (x : Fin n → Bool) (i : Fin n) :
    (encode F x).coeff i.val = if x i then (1 : F) else 0 := by
  rw [encode, finset_sum_coeff, sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ ne
    have hne : j.val ≠ i.val := fun e => ne (Fin.ext e)
    simp [coeff_monomial, hne]
  · simp

theorem injective : Function.Injective (encode F (n := n)) := by
  intro x y h
  funext i
  have eq := congrArg (fun p : Polynomial F => p.coeff i.val) h
  change (encode F x).coeff i.val = (encode F y).coeff i.val at eq
  rw [symbol, symbol] at eq
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem degree_bound (x : Fin n → Bool) (hn : n ≤ s) :
    (encode F x).natDegree ≤ s := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_monomial_le _).trans (i.isLt.le.trans hn)

variable [Fintype F]

def graph (x : Fin n → Bool) : Finset (F × F) :=
  univ.image fun a : F => (a, (encode F x).eval a)

theorem graph_mem (x : Fin n → Bool) (e : F × F) :
    e ∈ graph F x ↔ (encode F x).eval e.1 = e.2 := by
  obtain ⟨a,b⟩ := e
  simp [graph]

omit [Field F] in
theorem grid_size : (univ : Finset (F × F)).card = (Fintype.card F)^2 := by
  rw [card_univ, Fintype.card_prod, sq]

theorem polynomial_board (hn : n ≤ s) :
    Board (graph F (n := n)) univ (Fintype.card F) s := by
  constructor
  · exact fun _ => subset_univ _
  · intro x
    rw [graph, card_image_of_injective, card_univ]
    exact fun a b h => congrArg Prod.fst h
  · intro x y ne
    letI : DecidableEq (F × F) := fun _ _ => Classical.propDecidable _
    let p := encode F x - encode F y
    have hne : p ≠ 0 := sub_ne_zero.mpr (fun he => ne (injective F he))
    have hd : p.natDegree ≤ s :=
      (natDegree_sub_le _ _).trans (max_le (degree_bound F x hn) (degree_bound F y hn))
    refine le_trans ?_ (p.roots.toFinset_card_le.trans ((card_roots' p).trans hd))
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro e he
      obtain ⟨hx, hy⟩ := mem_inter.mp he
      rw [Multiset.mem_toFinset, mem_roots hne]
      change p.eval e.1 = 0
      exact (eval_sub _ _ _).trans (sub_eq_zero.mpr
        (((graph_mem F x e).mp hx).trans ((graph_mem F y e).mp hy).symm))
    · intro e he f hf eq
      have a := (graph_mem F x e).mp (mem_inter.mp he).1
      have b := (graph_mem F x f).mp (mem_inter.mp hf).1
      exact Prod.ext eq (a.symm.trans ((congrArg (encode F x).eval eq).trans b))

theorem polynomial_no_miss (hn : n ≤ s) (hs : 2 ≤ s)
    (hq : 64*s^5 ≤ Fintype.card F) (S : Finset (Fin n → Bool)) (hS : S.Nonempty) :
    ¬Miss (graph F) univ (Fintype.card F) s (s^2)
      (Fintype.card F / (2*s^2)) S ∅ := by
  have param := parameters s (Fintype.card F) hs hq
  exact no_miss (polynomial_board F hn) hS (le_trans (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2)) param.1) param.2

end PolynomialGraphs

end
end SatGrid
