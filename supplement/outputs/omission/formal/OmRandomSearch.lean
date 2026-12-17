import OmEight
import OmMulti

/- Compose the eight-tape estimate with the nested witness. The family of
   semantic response functions may have been extended on descriptions not
   used by the compiler. Such entries may be legal on every tape. -/
namespace Om
open Finset ListSearch
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 1400
set_option linter.unusedSectionVars false
variable {R T : Type} [Fintype R] [DecidableEq R] {l n : ℕ}

/-- Exact reverse prefix consumed by the step at zero-based index i. -/
def priorCoins {d : ℕ} (v : Fin d → R) (i : Fin d) : List R :=
  ((List.ofFn v).take i.val).reverse

theorem tape_ok (bad : List R → Finset R) (p : List R) {d : ℕ} (v : Fin d → R)
    (h : ¬ fails bad p d v) (i : Fin d) : v i ∉ bad (priorCoins v i ++ p) := by
  induction d generalizing p with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [fails,not_or] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [priorCoins] using h.1
    · simpa [priorCoins,List.ofFn_succ,List.take_succ_cons] using
        ih _ (fun j => v j.succ) h.2 j

def covered (l : ℕ) (h : 512 ≤ l) (v : Ver l) (e : R → Responses l)
    (D : Finset T) (err : T → Finset R) :=
  ∀ u, Fits (2^l) (Fintype.card (Small l)) u → ∀ c U A, U.card = block l →
    ∀ ρ, ¬Legal (query (slots l h) (batch (ordering l) (remaining v u)) c
      (hashReport (space l) U A)) (e ρ u c U A) → ∃ z ∈ D, ρ ∈ err z

theorem covered_ok {h : 512 ≤ l} {v : Ver l} {e : R → Responses l}
    {D : Finset T} {err : T → Finset R} (hc : covered l h v e D err)
    {ρ : R} (good : ρ ∉ D.biUnion err) : legalFor l h v (e ρ) := by
  intro u hu c U A hU
  by_contra bad
  exact good (mem_biUnion.mpr (hc u hu c U A hU ρ bad))

abbrev InnerRun (n l : ℕ) (R : Type) :=
  ℕ → Word n → Fin 7 → Ver (resize l) → List R → R → Responses (resize l)

def randomScan (hn : n ≤ 2^l) (φ : Word n → Bool)
    (outer : ℕ → Word n → R → Responses l) (inner : InnerRun n l R)
    (v : Fin 8 → R) :=
  nestedWitness hn φ (fun k x => outer k x (v 0))
    (fun k x i w => inner k x i w (priorCoins v i.succ) (v i.succ))

theorem random_scan_error (hn : n ≤ 2^l) (φ : Word n → Bool)
    (outer : ℕ → Word n → R → Responses l) (inner : InnerRun n l R)
    (t : ℕ) (V : List R → ℕ) (ds : List R → Finset T) (err : List R → T → Finset R)
    (size : ∀ p, (ds p).card ≤ 2^(V p+1))
    (reliable : ∀ p x, x ∈ ds p → 2^(V p+t+4) * (err p x).card ≤ Fintype.card R)
    (ho : ∀ k, k ≤ n → ∀ x h, covered l h (trial hn φ k x) (outer k x) (ds []) (err []))
    (hi : ∀ k, k ≤ n → ∀ x h i w p,
      covered (resize l) h w (inner k x i w p) (ds p) (err p)) :
    2^t * (univ.filter fun v : Fin 8 → R =>
      ¬ (φ (randomScan hn φ outer inner v) = true ↔ ∃ y, φ y = true)).card ≤
      Fintype.card R ^ 8 := by
  have ht := eight_levels t V ds err size reliable
  rw [Nesting.D_two] at ht
  apply le_trans _ ht
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra good
  have ok := tape_ok (fun p => (ds p).biUnion (err p)) [] v good
  apply (mem_filter.mp hv).2
  apply nested_witness
  · intro k hk x h
    apply covered_ok (ho k hk x h)
    simpa [priorCoins] using ok 0
  · intro k hk x h i w
    apply covered_ok (hi k hk x h i w _)
    simpa using ok i.succ

/-- Only the first two image tests affect the result. The default is w.
    Independence of the two membership decisions is unnecessary. -/
theorem canonical_error {r K : ℕ} (C : Word r → Bits K) (u v w : Bits K)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (f : R → Bits K → Bool)
    (herr : ∀ z, 12*(univ.filter fun i => ¬(f i z = true ↔ ∃ x, C x = z)).card ≤ Fintype.card R) :
    ∃ y, Legal C y ∧ 6*(univ.filter fun i => three (f i) u v w ≠ y).card ≤ Fintype.card R := by
  let hit := fun z => decide (∃ x, C x = z)
  let B := fun z => univ.filter fun i => ¬(f i z = true ↔ ∃ x, C x = z)
  refine ⟨_,converse C hit (by simp [hit]) u v w huv huw hvw,?_⟩
  have sub : (univ.filter fun i => three (f i) u v w ≠ three hit u v w) ⊆ B u ∪ B v := by
    intro i hi
    by_contra h
    have he (z) (hz : i ∉ B z) : f i z = hit z := by
      apply Bool.eq_iff_iff.mpr
      simpa [hit,B] using hz
    apply (mem_filter.mp hi).2
    rw [three,three,he u (fun h' => h (mem_union_left _ h')),he v (fun h' => h (mem_union_right _ h'))]
  apply (Nat.mul_le_mul_left 6 ((card_le_card sub).trans (card_union_le _ _))).trans
  dsimp only [B]
  have := herr u
  have := herr v
  omega

end
end Om
