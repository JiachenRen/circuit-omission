import OmReduction
import OmScale
import Mathlib.FieldTheory.Finite.GaloisField

/- Close every field, length, index capacity and probability parameter
   of the finite reduction. No complexity class is defined by this file. -/
namespace Om
noncomputable section
open Finset ListSearch
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 900

abbrev Small (l : ℕ) := GaloisField 2 (5*l+6)
abbrev Large (l : ℕ) := GaloisField 2 (80*l)
def arity (l : ℕ) := 2^(5*l+6)*2^(5*l+6)*(2^l+1)
def wires (l : ℕ) := 2^(60*l)

theorem small_size (l : ℕ) : Fintype.card (Small l) = 2^(5*l+6) :=
  GaloisField.card 2 _ (by omega)

theorem large_size (l : ℕ) (hl : 512 ≤ l) : Fintype.card (Large l) = 2^(80*l) :=
  GaloisField.card 2 _ (by omega)

def ordering (l : ℕ) : Fin (arity l) ≃ Labels (Small l) (2^l) :=
  (Fintype.equivFinOfCardEq (by
    simp only [Labels,Cell,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
      small_size,arity])).symm

def slots (l : ℕ) (hl : 512 ≤ l) : Slot (arity l) (2^l) ↪ Fin (wires l) :=
  Classical.choice (packing (numeric_budget l hl).1)

abbrev Replies (l : ℕ) := Finset (Word (2^l)) → ℕ → Finset (Large l) →
    Mat (width (wires l)) (space l) → Bits (width (wires l))

def Correct (l : ℕ) (hl : 512 ≤ l) (e : Replies l) :=
  ∀ W c U A, U.card = block l →
    Legal (query (slots l hl) (batch (ordering l) W) c (hashReport (space l) U A)) (e W c U A)

def solve (l : ℕ) (e : Replies l) (φ : Word (2^l) → Bool) : Bool :=
  decideBatch (2^(16*l)) (block l) (width (wires l)) (space l) (space l) (space l)
    (ordering l) e φ

/-- Quantified over every Boolean verifier, including unsatisfiable verifiers,
    and every legal response table. No unproved parameter inequalities remain. -/
theorem omission_decides (l : ℕ) (hl : 512 ≤ l) (e : Replies l) (hc : Correct l hl e)
    (φ : Word (2^l) → Bool) : solve l e φ = true ↔ ∃ x, φ x = true := by
  obtain ⟨_,hs,hj,hq,hm,hb,ha,hn,hg,hi,hh⟩ := numeric_budget l hl
  refine finite_reduction (2^(16*l)) (block l) (width (wires l)) (space l) (space l)
    (space l) (ordering l) (slots l hl) e hc hs hj ?_ ?_ ?_ ?_ ?_ hn ?_ ?_ hh φ
  · rw [large_size l hl]; exact hq
  · rw [wires,width_eq l (by omega)]; rfl
  · rw [large_size l hl]; exact hm
  · rw [large_size l hl]; exact hb
  · rw [large_size l hl]; exact ha
  · rw [small_size]; exact hg
  · rw [large_size l hl]; exact hi

/-- Legality does not conceal existence of an outside word. -/
theorem legal_word {r K : ℕ} (hk : 2 ≤ K) (C : Word r → Bits K) :
    ∃ v, Legal C v := by
  by_cases h : (univ.image C).card ≤ 2
  · have hl : 4 ≤ Fintype.card (Bits K) := by
      rw [card_bits]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
    by_contra! hno
    have hs : univ ⊆ univ.image C := by
      intro y _
      by_contra hny
      exact hno y (fun _ => hny)
    have ht := card_le_card hs
    rw [card_univ] at ht
    omega
  · exact ⟨0,fun t => (h t).elim⟩

theorem legal_replies (l : ℕ) (hl : 512 ≤ l) : ∃ e, Correct l hl e := by
  have hk : 2 ≤ width (wires l) := le_max_left _ _
  let pick := fun C : Word (wires l) → Bits (width (wires l)) =>
    Classical.choose (legal_word hk C)
  refine ⟨fun W c U A => pick (query (slots l hl) (batch (ordering l) W) c
      (hashReport (space l) U A)),?_⟩
  intro W c U A _
  exact Classical.choose_spec (legal_word hk
    (query (slots l hl) (batch (ordering l) W) c (hashReport (space l) U A)))

end
end Om
