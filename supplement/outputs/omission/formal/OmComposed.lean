import OmLayer
import OmReached

/- One list of independent tapes, eight stages, and a single witness.
   Only the smaller predicates reached during the exact evaluation have
   to be implemented. No list of exceptional descriptions is supplied. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false

variable {l t n : ℕ} {R : Type} [Fintype R] [DecidableEq R] {a : Oracle}

theorem enough (hl : 2^512 ≤ l) : 512 ≤ l := (by norm_num : 512 ≤ 2^512).trans hl

abbrev Variants (l : ℕ) (R : Type) :=
  Fin 7 → Ver (resize l) → List R → Parts (resize l)

variable (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)

def schedule : List R → StageImpl R a t
  | [] => stage Top
  | p::ps => stage (Lo (p::ps))

theorem schedule_succ (v : Fin 8 → R) (i : Fin 7) :
    schedule Top Lo (priorCoins v i.succ) = stage (Lo (priorCoins v i.succ)) := by
  cases h : priorCoins v i.succ with
  | nil =>
    have hh := congrArg List.length h
    simp [priorCoins] at hh
  | cons => rfl

def inside (hl : 2^512 ≤ l) (G : Variants l R) (v : Fin 8 → R) : Inner l :=
  fun i p => compiledAnswers (Lo (priorCoins v i.succ)) (inner_scale l hl)
    (G i p (priorCoins v i.succ)) (v i.succ)

def ready (G : Variants l R) (v : Fin 8 → R) (i : Fin 7) (p : Ver (resize l)) :=
  realizes (Lo (priorCoins v i.succ)) p (G i p (priorCoins v i.succ))

def compiles (hl : 2^512 ≤ l) (f : Ver l) (g : Parts l) (G : Variants l R) (v : Fin 8 → R) :=
  stays (brute _) (onlyInvoked l (ready Lo G v))
    (program l f (compiledAnswers Top (enough hl) g (v 0)))

theorem compiled_exact (hl : 2^512 ≤ l) (f : Ver l) (g : Parts l) (G : Variants l R)
    (v : Fin 8 → R) (ho : realizes Top f g) (hr : compiles Top Lo hl f g G v)
    (good : ¬∃ i, violates (schedule Top Lo (priorCoins v i)) (v i)) :
    nested l f (compiledAnswers Top (enough hl) g (v 0)) (inside Lo hl G v) = true ↔
      ∃ x, f x = true := by
  refine reached_exact hl f _ _ (ready Lo G v) (fun _ =>
    compiled_legal Top (enough hl) f g ho (v 0) ?_) hr ?_
  · intro bad
    exact good ⟨0,by simpa [priorCoins,schedule] using bad⟩
  · intro i p hp
    refine compiled_legal _ _ _ _ hp (v i.succ) ?_
    intro bad
    exact good ⟨i.succ,by rw [schedule_succ]; exact bad⟩

def compiledScan (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (φ : Word n → Bool)
    (out : ℕ → Word n → Parts l) (inner : ℕ → Word n → Variants l R) (v : Fin 8 → R) :=
  prefixScan (fun k x => nested l (trial hn φ k x)
    (compiledAnswers Top (enough hl) (out k x) (v 0)) (inside Lo hl (inner k x) v)) n

theorem compiled_scan_error (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (φ : Word n → Bool)
    (out : ℕ → Word n → Parts l) (inner : ℕ → Word n → Variants l R)
    (ho : ∀ k, k ≤ n → ∀ x, realizes Top (trial hn φ k x) (out k x))
    (hr : ∀ v k, k ≤ n → ∀ x, compiles Top Lo hl (trial hn φ k x) (out k x) (inner k x) v) :
    2^t * (univ.filter fun v : Fin 8 → R =>
      ¬ (φ (compiledScan Top Lo hl hn φ out inner v) = true ↔ ∃ y, φ y = true)).card ≤
      Fintype.card R ^ 8 := by
  apply le_trans _ (simultaneous_eight a t (schedule Top Lo))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra good
  apply (mem_filter.mp hv).2
  apply scan_exact
  intro k hk x
  exact (compiled_exact Top Lo hl _ _ _ v (ho k hk x) (hr v k hk x) good).trans
    (trial_exact hn φ k x)

end
end Om
