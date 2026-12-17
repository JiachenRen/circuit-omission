import OmTail
import OmBase

/- R129: amplification of a canonical answer, one random string for all descriptions,
   and completion of answers that are legal where they are used. -/
namespace Om
open Finset
open scoped Classical

/-- The value taken by more than half of the runs, or the default. -/
noncomputable def strictMajority {N : ℕ} {O : Type} [DecidableEq O] (xs : Fin N → O) (d : O) : O :=
  if h : ∃ o, N < 2 * (univ.filter fun i => xs i = o).card then Classical.choose h else d

theorem strictMajority_eq {N : ℕ} {O : Type} [DecidableEq O] (xs : Fin N → O) (d o : O)
    (h : N < 2 * (univ.filter fun i => xs i = o).card) : strictMajority xs d = o := by
  have uniq : ∀ y, N < 2 * (univ.filter fun i => xs i = y).card → y = o := by
    intro y hy
    by_contra hn
    have hd : Disjoint (univ.filter fun i => xs i = y) (univ.filter fun i => xs i = o) :=
      disjoint_left.mpr (fun i h1 h2 => hn ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hc := (card_union_of_disjoint hd).symm.trans_le (card_le_univ _)
    rw [Fintype.card_fin] at hc
    omega
  rw [strictMajority,dif_pos (show ∃ y, N < 2 * (univ.filter fun i => xs i = y).card from ⟨o,h⟩)]
  exact uniq _ (Classical.choose_spec (show ∃ y, N < 2 * (univ.filter fun i => xs i = y).card from ⟨o,h⟩))

/-- Plurality over `2M` independent runs misses a canonical answer of probability at least
    `2/3` with probability at most `(8/9)^M`. -/
theorem majority_error {R O : Type} [Fintype R] [DecidableEq R] [DecidableEq O]
    (out : R → O) (c d : O) (M : ℕ)
    (hc : 3 * (univ.filter fun ρ => out ρ ≠ c).card ≤ Fintype.card R) :
    9 ^ M * (univ.filter fun ρ : Fin (2 * M) → R =>
        strictMajority (fun i => out (ρ i)) d ≠ c).card
      ≤ 8 ^ M * Fintype.card R ^ (2 * M) := by
  apply le_trans _ (manyIn_3 _ M hc)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro f hf
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [mem_filter,mem_univ,true_and]
  by_contra! hl
  have ht := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => out (f i) = c)
  rw [card_univ,Fintype.card_fin] at ht
  simp only [ne_eq] at hl
  exact (mem_filter.mp hf).2 (strictMajority_eq (fun i => out (f i)) d c (by change 2*M < 2*(univ.filter fun i => out (f i) = c).card; omega))

/-- Twelve runs per bit of reliability suffice: `(8/9)^{6m} ≤ 2^{-m}`. -/
theorem twelve_runs (m : ℕ) : 2 ^ m * 8 ^ (6 * m) ≤ 9 ^ (6 * m) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- One random string serves every description in a family of at most `2^(V+1)`. -/
theorem union_good {Dsc R : Type} [Fintype R] [DecidableEq R] (descs : Finset Dsc)
    (bad : Dsc → Finset R) (V r : ℕ) (hD : descs.card ≤ 2 ^ (V + 1))
    (hbad : ∀ d ∈ descs, 2 ^ (V + r + 2) * (bad d).card ≤ Fintype.card R) :
    2 ^ (r + 1) * (descs.biUnion bad).card ≤ Fintype.card R := by
  calc
    _ ≤ 2^(r+1) * ∑ d ∈ descs, (bad d).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ Fintype.card R := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 2) (V+1))
      rw [← mul_assoc,← pow_add,show V+1+(r+1)=V+r+2 by omega,mul_sum]
      apply (sum_le_sum hbad).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hD

/-- Answers legal on a set of queries extend to answers legal on every query. -/
theorem extend_legal {Tag : Type} {K : ℕ} (hK : 2 ≤ K) (In : Tag → Type)
    [∀ τ, Fintype (In τ)] (fn : (τ : Tag) → In τ → Bits K) (Ω₀ : Tag → Bits K) (Qs : Set Tag)
    (h₀ : ∀ τ ∈ Qs, (univ.image (fn τ)).card ≤ 2 → Ω₀ τ ∉ univ.image (fn τ)) :
    ∃ Ω : Tag → Bits K, (∀ τ, (univ.image (fn τ)).card ≤ 2 → Ω τ ∉ univ.image (fn τ)) ∧
      ∀ τ ∈ Qs, Ω τ = Ω₀ τ := by
  have hex (τ : Tag) : ∃ v, (univ.image (fn τ)).card ≤ 2 → v ∉ univ.image (fn τ) := by
    by_cases h : (univ.image (fn τ)).card ≤ 2
    · have h4 : 4 ≤ Fintype.card (Bits K) := by
        rw [card_bits]; exact Nat.pow_le_pow_right (by decide : 0 < 2) hK
      by_contra! hn
      have he : univ ⊆ univ.image (fn τ) := fun v _ => (hn v).2
      have hh := card_le_card he
      rw [card_univ] at hh
      omega
    · exact ⟨0,fun t => (h t).elim⟩
  choose v hv using hex
  refine ⟨fun τ => if τ ∈ Qs then Ω₀ τ else v τ, ?_, fun τ h => if_pos h⟩
  intro τ
  dsimp only
  split
  · exact h₀ _ ‹_›
  · exact hv _

end Om
