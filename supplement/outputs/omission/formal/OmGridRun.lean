import SatGrid
import ListSearch
import OmGreedy

/- R40 with implicit indices: the grid procedure on decoded records and approximate counts. -/
namespace Om
open Finset SatGrid ListSearch
open scoped Classical

set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable (F : Type) [Field F] [Fintype F] {n : ℕ}
  {I : Type} [Fintype I] [DecidableEq I]

abbrev Cell (F : Type) := F × F

noncomputable local instance cellEq : DecidableEq (Cell F) := Classical.typeDecidableEq _

/-- Indices whose decoded support is dense enough to be kept. -/
noncomputable def retained (D : I → Record (Cell F) n) : Finset I :=
  univ.filter fun ι => Fintype.card F ^ 2 ≤ 2 * n * (D ι).1.card

/-- Accept if some decoded record reads an assignment satisfying the input at some cell. -/
noncomputable def singletonTest (φ : Word n → Bool) (D : I → Record (Cell F) n) : Bool :=
  decide (∃ ι e, φ ((D ι).2 e) = true)

/-- One group of fresh cells, chosen by approximate greedy hitting of retained supports. -/
noncomputable def stageGroup (dec : Finset (Word n) → I → Record (Cell F) n)
    (est : Finset (Word n) → Finset (Cell F) → Finset I → Cell F → ℝ)
    (W : Finset (Word n)) (H : Finset (Cell F)) : Finset (Cell F) :=
  greedyA (fun ι => (dec W ι).1) (est W H) (retained F (dec W)) (n ^ 2)

noncomputable def gridRun (φ : Word n → Bool) (dec : Finset (Word n) → I → Record (Cell F) n)
    (est : Finset (Word n) → Finset (Cell F) → Finset I → Cell F → ℝ) :
    ℕ → Finset (Word n) → Finset (Cell F) → Bool
  | 0, W, _ => singletonTest F φ (dec W)
  | r + 1, W, H => singletonTest F φ (dec W) ||
      gridRun φ dec est r (cut (graph F) W (stageGroup F dec est W H))
        (H ∪ stageGroup F dec est W H)

theorem gridRun_sound (φ : Word n → Bool) (dec : Finset (Word n) → I → Record (Cell F) n)
    (est : Finset (Word n) → Finset (Cell F) → Finset I → Cell F → ℝ) (T : ℕ)
    (W : Finset (Word n)) (H : Finset (Cell F)) :
    gridRun F φ dec est T W H = true → ∃ x, φ x = true := by
  induction T generalizing W H with
  | zero =>
    intro h
    simp only [gridRun,singletonTest,decide_eq_true_eq] at h
    obtain ⟨i,e,he⟩ := h
    exact ⟨_,he⟩
  | succ t ih =>
    intro h
    rw [gridRun,Bool.or_eq_true] at h
    rcases h with h|h
    · simp only [singletonTest,decide_eq_true_eq] at h
      obtain ⟨i,e,he⟩ := h
      exact ⟨_,he⟩
    · exact ih _ _ h

theorem gridRun_complete (φ : Word n → Bool) (dec : Finset (Word n) → I → Record (Cell F) n)
    (est : Finset (Word n) → Finset (Cell F) → Finset I → Cell F → ℝ)
    (hn : 2 ≤ n) (hq : 64 * n ^ 5 ≤ Fintype.card F) (hI : Fintype.card I < 2 ^ (n / 1024))
    (hdec : ∀ W, ∃ ι, dec W ι = truth (graph F) W)
    (hest : ∀ W H, Approx (fun ι => (dec W ι).1) H (est W H))
    (hsat : ∃ x, φ x = true) :
    gridRun F φ dec est (Fintype.card F / (2 * n ^ 2)) (univ.filter fun x => φ x = true) ∅
      = true := by
  let S := univ.filter fun x => φ x = true
  have hS : S.Nonempty := by simpa [S,Finset.Nonempty]
  let q := Fintype.card F
  have hn' : 0 < n := by omega
  have hq' : 2*n ≤ q := by
    have hw : n ≤ n^5 := by simpa using Nat.pow_le_pow_right hn' (by decide : 1 ≤ 5)
    dsimp [q]; omega
  have fail (k : ℕ) (W : Finset (Word n)) (H : Finset (Cell F)) (hw : W ⊆ S)
      (cap : 2*(H.card+k*n^2) ≤ q) (bad : gridRun F φ dec est k W H ≠ true) :
      Miss (graph F) univ q n (n^2) k W H := by
    have nonsing (W' : Finset (Word n)) (sub : W' ⊆ S)
        (no : singletonTest F φ (dec W') ≠ true) : ¬Isolated (graph F) univ W' := by
      obtain ⟨i,hi⟩ := hdec W'
      apply ListSearch.no_singleton (graph F) sub (R := {dec W' i}) (by simp [hi])
      intro recd hr e he
      rw [mem_singleton.mp hr] at he
      exact no (decide_eq_true (show ∃ j u, φ ((dec W' j).2 u) = true from
        ⟨i,e,(mem_filter.mp he).2⟩))
    induction k generalizing W H with
    | zero => exact .stop (nonsing W hw bad)
    | succ k ih =>
      rw [gridRun,ne_eq,Bool.or_eq_true,not_or] at bad
      let D := dec W
      let R := retained F D
      have hR : R.card < 2^(n/1024) := (card_le_univ _).trans_lt hI
      have hg : Fintype.card (Cell F) = q^2 := by rw [Fintype.card_prod,sq]
      have hd : DenseI (fun i => (D i).1) H (4*n) R :=
        denseI_grid _ H hg hq' (by omega) (fun _ hi => (mem_filter.mp hi).2)
      obtain ⟨hf,hs,ht⟩ := greedyA_hits _ _ (by omega : 0 < 4*n) (hest W H) hd
        (by rw [show 256*(4*n)=1024*n by omega]; exact budgetA hn' hR)
      change Disjoint H (stageGroup F dec est W H) at hf
      change (stageGroup F dec est W H).card ≤ n^2 at hs
      refine .step (nonsing W hw bad.1) (subset_univ _) hf hs ?_ (ih _ _ ?_ ?_ bad.2)
      · intro hlarge
        obtain ⟨i,hi⟩ := hdec W
        have hi' : D i = truth (graph F) W := hi
        have hr : i ∈ R := mem_filter.mpr ⟨mem_univ _,by rw [hi']; exact hlarge⟩
        have h := ht i hr
        change ((D i).1 ∩ stageGroup F dec est W H).Nonempty at h
        rw [hi'] at h
        exact h
      · exact fun _ hx => hw (mem_filter.mp hx).1
      · change (stageGroup F dec est W H).card ≤ n^2 at hs
        have hu := card_union_le H (stageGroup F dec est W H)
        rw [Nat.succ_mul k] at cap
        omega
  by_contra h
  exact polynomial_no_miss F (le_refl n) hn hq S hS
    (fail _ S ∅ (Subset.refl _) (by simpa [q] using (parameters n _ hn hq).1) h)

end Om
