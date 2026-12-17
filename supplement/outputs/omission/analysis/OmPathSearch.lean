import OmMetered

/- Joint statement. Time is bounded without assuming the tapes are
   good. The probabilistic conclusion discards only the previously
   counted event of an illegal reply. The program-realization premise
   and the costs of deterministic instructions remain explicit. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 690000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
noncomputable section

def scanWork (A : ℕ) (test : ℕ → Word n → Bool) (pay : ℕ → Word n → ℕ) : ℕ → ℕ
  | 0 => A
  | k+1 =>
      let x := prefixScan test k
      scanWork A test pay k + (A + pay (k+1) (extendAt x k false))

theorem scanWork_le (A P : ℕ) (test : ℕ → Word n → Bool) (pay : ℕ → Word n → ℕ)
    (hp : ∀ i, i ≤ n → ∀ x, pay i x ≤ P) (k : ℕ) (hk : k ≤ n) :
    scanWork A test pay k ≤ (k+1)*(A+P) := by
  induction k with
  | zero => rw [scanWork,zero_add,one_mul]; omega
  | succ k ih =>
    rw [scanWork,Nat.succ_mul (k+1)]
    exact Nat.add_le_add (ih (by omega)) (Nat.add_le_add_left (hp _ hk _) _)

variable {R : Type} [Fintype R] [DecidableEq R] {a : Oracle}
  (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)
  (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1)
  (D A : ℕ) (test : (Fin 8 → R) → ℕ → Word n → Bool)
  (pay : (Fin 8 → R) → ℕ → Word n → ℕ)

/-- Quantification over arbitrary tapes is essential in the clock
    premise. No promise or success probability appears in its bound. -/
def Realization (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)
    (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1) (D A : ℕ)
    (test : (Fin 8 → R) → ℕ → Word n → Bool) (pay : (Fin 8 → R) → ℕ → Word n → ℕ) :=
  ∀ v k, k ≤ n → ∀ x,
    Metered Lo hl v D A
      (program l (trial hn (fun y => ev a Top.prev C y 0) k x)
        (compiledAnswers Top (enough hl) (restrictions hn C k x) (v 0)))
      (test v k x) (pay v k x)

theorem realized_time (run : Realization Top Lo hl hn C D A test pay)
    (v : Fin 8 → R) :
    scanWork A (test v) (pay v) n ≤ (n+1)*(A+price l D A) := by
  apply scanWork_le _ _ _ _ _ _ le_rfl
  intro k hk x
  exact common_time _ _ _ _ (billed Lo hl v _ _ _ (run v k hk x))

theorem metered_search (ho : capacity Top (prefixCost (2^l) n (cost C)))
    (run : Realization Top Lo hl hn C D A test pay) :
    (∀ v, scanWork A (test v) (pay v) n ≤ (n+1)*(A+price l D A)) ∧
    2^t * (univ.filter fun v : Fin 8 → R =>
      ¬ (ev a Top.prev C (prefixScan (test v) n) 0 = true ↔ ∃ y, ev a Top.prev C y 0 = true)).card ≤
      Fintype.card R ^ 8 := by
  refine ⟨realized_time Top Lo hl hn C D A test pay run,?_⟩
  apply le_trans _ (simultaneous_eight a t (schedule Top Lo))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hg
  apply (mem_filter.mp hw).2
  apply scan_exact (fun y => ev a Top.prev C y 0) (test w)
  intro k hk x
  have b := build_ok Top (enough hl) _ ho _ _ (prefix_cost hn C k x)
    (trial_net a Top.prev hn C k x)
  have hg0 : ¬violates (stage Top) (w 0) := by
    intro bad
    exact hg ⟨0,by simpa [priorCoins,schedule] using bad⟩
  have h := compiled_legal Top (enough hl) _ _ b (w 0) hg0
  rw [metered_exact Top Lo hl w hg _ _ _ (run w k hk x),
    program_eq _ (enough hl) _ (brute_exact _ _),restrictions,history_decides _ (enough hl) _ _ h]
  exact trial_exact hn (fun y => ev a Top.prev C y 0) k x

/-- This is one polynomial in the external input parameter. It covers
    the padded exhaustive branch, all prefixes, and all realizations
    meeting the same cost convention. -/
theorem one_clock (D : ℕ) {op bits : ℕ → ℕ} (ha : Poly op) (hb : Poly bits) :
    ∃ W : ℕ → ℕ, Poly W ∧ ∀ i,
    let n := bits i
    let l := paddedLog n
    let A := op i
    (l < 2^512 → (n+1)*(A+A*(univ : Finset (Word (2^l))).card) ≤ W i) ∧
    (∀ hl : 2^512 ≤ l, ∀ {a : Oracle} {t : ℕ}
        (T : Layer l R a t) (L : List R → Layer (resize l) R a t)
        (C : Net n 1) (f : (Fin 8 → R) → ℕ → Word n → Bool)
        (c : (Fin 8 → R) → ℕ → Word n → ℕ),
        Realization T L hl (pad_range n).1 C D A f c →
        ∀ v, scanWork A (f v) (c v) n ≤ W i) := by
  refine ⟨fun i => overall D (op i) (bits i),overall_poly D ha hb,?_⟩
  intro i n l A
  constructor
  · intro h
    change _ ≤ overall D A n
    unfold overall
    simp only [show ¬2^512 ≤ paddedLog n from not_le.mpr h,if_false,
      Word,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact le_rfl
  · intro h a t T L C f c r v
    change _ ≤ overall D A n
    unfold overall
    simp only [show 2^512 ≤ paddedLog n from h,if_true]
    exact realized_time T L h (pad_range n).1 C D A f c r v


end
end Om
