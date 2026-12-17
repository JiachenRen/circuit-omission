import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Finset.Card

/- The list of the L symbols with the largest key, ties broken by a fixed injection. -/
namespace Om
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

/-- Symbols strictly above `a` in the order by key, then by tie-break label. -/
noncomputable def above (key : A → ℝ) (r : A → ℕ) (a : A) : Finset A :=
  univ.filter fun b => key a < key b ∨ (key a = key b ∧ r a < r b)

/-- The `L` best symbols. -/
noncomputable def top (key : A → ℝ) (r : A → ℕ) (L : ℕ) : Finset A :=
  univ.filter fun a => (above key r a).card < L

lemma rank_lt (key : A → ℝ) (r : A → ℕ) {a b : A}
    (h : key b < key a ∨ (key b = key a ∧ r b < r a)) :
    (above key r a).card < (above key r b).card := by
  apply card_lt_card
  constructor
  · intro x hx
    simp only [above,mem_filter,mem_univ,true_and] at *
    rcases h with h|⟨h,e⟩ <;> rcases hx with g|⟨g,f⟩
    · exact Or.inl (h.trans g)
    · exact Or.inl (h.trans_eq g)
    · exact Or.inl (h.trans_lt g)
    · exact Or.inr ⟨h.trans g,e.trans f⟩
  · intro hs
    have hh := hs (show a ∈ above key r b from mem_filter.mpr ⟨mem_univ _,h⟩)
    simp [above] at hh

theorem top_card (key : A → ℝ) (r : A → ℕ) (hr : Function.Injective r) (L : ℕ)
    (hL : L ≤ Fintype.card A) : (top key r L).card = L := by
  let f := fun x => (above key r x).card
  have inj : Function.Injective f := by
    intro a b h
    change (above key r a).card = (above key r b).card at h
    rcases lt_trichotomy (key a) (key b) with l|e|g
    · exact (h.symm.not_lt (rank_lt key r (Or.inl l))).elim
    · rcases lt_trichotomy (r a) (r b) with l|t|g
      · exact (h.symm.not_lt (rank_lt key r (Or.inr ⟨e,l⟩))).elim
      · exact hr t
      · exact (h.not_lt (rank_lt key r (Or.inr ⟨e.symm,g⟩))).elim
    · exact (h.not_lt (rank_lt key r (Or.inl g))).elim
  have all : univ.image f = range (Fintype.card A) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨a,_,rfl⟩ := mem_image.mp hn
      apply mem_range.mpr
      rw [← card_univ]
      exact card_lt_card ⟨subset_univ _,fun h => by
        have := h (mem_univ a); simp [above] at this⟩
    · rw [card_range,card_image_of_injective _ inj,card_univ]
  have him : (top key r L).image f = range L := by
    ext n
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_filter.mp ha).2
    · intro h
      have lt := mem_range.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (show n ∈ univ.image f by
        rw [all]; exact mem_range.mpr (lt.trans_le hL))
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,lt⟩,rfl⟩
  rw [← card_image_of_injective _ inj,him,card_range]

theorem top_dominates (key : A → ℝ) (r : A → ℕ) (_hr : Function.Injective r) (L : ℕ) :
    ∀ a ∈ top key r L, ∀ b, b ∉ top key r L → key b ≤ key a := by
  intro a ha b hb
  apply le_of_not_gt
  intro h
  exact hb (mem_filter.mpr ⟨mem_univ _,(rank_lt key r (Or.inl h)).trans (mem_filter.mp ha).2⟩)

end Om
