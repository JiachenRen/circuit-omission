import FreshCover
import SatGrid

/- Adaptive list answers, with arbitrary false records. A failed search has
   rejected every candidate against the original witness set at every call. -/
namespace ListSearch
noncomputable section
open Finset SatGrid FreshCover
open scoped Classical
set_option maxHeartbeats 1400000

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Record (E : Type) (n : ℕ) := Finset E × (E → Word n)
abbrev Reports (E : Type) (n : ℕ) := Finset (Record E n)

variable {E : Type} [Fintype E] {s q n : ℕ} (G : Word n → Finset E)

def bits (x : Word n) (i : ℕ) : Bool := if h : i < n then x ⟨i,h⟩ else false
def truth (W : Finset (Word n)) : Record E n :=
  (support G univ W, fun e i => answers G bits W e i.val)

def retain (q s : ℕ) (R : Reports E n) : Family E :=
  (R.image Prod.fst).filter fun U => q^2 ≤ 2*s*U.card

def rejects (S : Finset (Word n)) (R : Reports E n) :=
  ∀ recd ∈ R, ∀ e, recd.2 e ∉ S

theorem no_singleton {S W : Finset (Word n)} {R : Reports E n}
    (sub : W ⊆ S) (hr : truth G W ∈ R) (hn : rejects S R) : ¬Isolated G univ W := by
  intro hi
  obtain ⟨e,_,x,hx,he⟩ := readout bits hi
  have got : (truth G W).2 e = x := by
    funext i
    change answers G bits W e i.val = x i
    rw [he]
    simp [bits,i.isLt]
  apply hn _ hr e
  rw [got]
  exact sub hx

variable [Nonempty E]

def select (q s : ℕ) (H : Finset E) (R : Reports E n) :=
  greedy H (retain q s R) (s^2)

theorem select_ok {W : Finset (Word n)} {R : Reports E n} {H : Finset E}
    (hs : 0 < s) (hq : 2*s ≤ q) (hc : Fintype.card E = q^2) (hh : 2*H.card ≤ q)
    (hr : truth G W ∈ R) (hb : R.card < 2^(s/4)) :
    Disjoint H (select q s H R) ∧ (select q s H R).card ≤ s^2 ∧
      (q^2 ≤ 2*s*(support G univ W).card →
        (support G univ W ∩ select q s H R).Nonempty) := by
  have h : (retain q s R).card ≤ R.card :=
    (card_filter_le _ _).trans card_image_le
  have hd : ∀ U ∈ retain q s R, q^2 ≤ 2*s*U.card := fun _ hu => (mem_filter.mp hu).2
  obtain ⟨hf,hc',ht⟩ := grid_cover hs hc hq hh hd (budget hs (lt_of_le_of_lt h hb))
  refine ⟨hf,hc',fun hlarge => ht _ ?_⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,hr,rfl⟩,hlarge⟩

/-- An arbitrary sequence of bad answer lists, each containing the two
    true answer columns. The final check needs no cardinality bound. -/
inductive Failure (G : Word n → Finset E) (q s : ℕ) (S : Finset (Word n)) :
    ℕ → Finset (Word n) → Finset E → Prop
  | stop {W H} (R : Reports E n) (accurate : truth G W ∈ R) (fail : rejects S R) :
      Failure G q s S 0 W H
  | step {k W H} (R : Reports E n) (accurate : truth G W ∈ R)
      (small : R.card < 2^(s/4)) (fail : rejects S R)
      (later : Failure G q s S k (cut G W (select q s H R)) (H ∪ select q s H R)) :
      Failure G q s S (k+1) W H

theorem to_miss {S W : Finset (Word n)} {H : Finset E} {k : ℕ}
    (hs : 0 < s) (hq : 2*s ≤ q) (hc : Fintype.card E = q^2)
    (f : Failure G q s S k W H) :
    W ⊆ S → 2*(H.card+k*s^2) ≤ q → Miss G univ q s (s^2) k W H := by
  induction f with
  | stop R hr hn =>
    exact fun hw _ => .stop (no_singleton G hw hr hn)
  | @step k W H R hr hb hn _ ih =>
    intro hw cap
    obtain ⟨hf,hd,ht⟩ := select_ok G hs hq hc (by omega : 2*H.card ≤ q) hr hb
    refine .step (no_singleton G hw hr hn) (subset_univ _) hf hd ht (ih ?_ ?_)
    · exact fun _ hx => hw (mem_filter.mp hx).1
    · have hu := card_union_le H (select q s H R)
      rw [Nat.succ_mul k] at cap
      omega

/-- The true answer and a cardinality cap suffice at every step.
    There is no assumed ability to recognize which report is true. -/
theorem polynomial_no_failure (K : Type) [Field K] [Fintype K]
    (hn : n ≤ s) (hs : 2 ≤ s) (hq : 64*s^5 ≤ Fintype.card K)
    (S : Finset (Word n)) (hS : S.Nonempty) :
    ¬ Failure (graph K) (Fintype.card K) s S (Fintype.card K / (2*s^2)) S ∅ := by
  intro bad
  have hs' : 0 < s := by omega
  have hpow : s ≤ s^5 := by simpa using Nat.pow_le_pow_right hs' (by decide : 1 ≤ 5)
  have cap := (parameters s (Fintype.card K) hs hq).1
  apply polynomial_no_miss K hn hs hq S hS
  apply to_miss (graph K) hs' (by omega) _ bad (Subset.refl _)
  · simpa using cap
  · rw [Fintype.card_prod,sq]

end
end ListSearch
