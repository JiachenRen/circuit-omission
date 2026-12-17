import OmBlackBox

/- Cache each answer by description, consuming a fresh tape block only on a
   miss. Prove semantic preservation and a weighted bound on every path. -/
namespace Om
open Finset DTree
open scoped Classical
noncomputable section
variable {Q A O : Type} [DecidableEq Q]
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

def cache (m : Q → Option A) : DTree Q A O → DTree Q A O
  | .leaf o => .leaf o
  | .node q k => match m q with
    | some a => cache m (k a)
    | none => .node q (fun a => cache (Function.update m q (some a)) (k a))

theorem cache_run (m : Q → Option A) (T : DTree Q A O) (f : Q → A)
    (h : ∀ q a, m q = some a → f q = a) : (cache m T).run f = T.run f := by
  induction T generalizing m with
  | leaf o => rfl
  | node q k ih =>
    rw [cache,run]
    split
    · rename_i a ha
      rw [h _ _ ha,ih a m h]
    · rw [run]
      apply ih
      intro i a hi
      by_cases he : i = q
      · subst i; simpa using hi
      · exact h i a (by simpa [he] using hi)

theorem cache_fresh (m : Q → Option A) (T : DTree Q A O) (seen : List Q)
    (h : ∀ q ∈ seen, m q ≠ none) : (cache m T).NoRepeat seen := by
  induction T generalizing m seen with
  | leaf _ => trivial
  | node q k ih =>
    rw [cache]
    split
    · exact ih _ m seen h
    · rename_i hm
      rw [NoRepeat]
      refine ⟨fun hq => h q hq hm,fun a => ih a _ _ ?_⟩
      intro i hi
      by_cases he : i = q
      · subst i; simp
      · simpa [he] using h i ((List.mem_cons.mp hi).resolve_left he)

theorem depth_step (T : DTree Q A O) (d : ℕ) (h : T.DepthLE d) : T.DepthLE (d+1) := by
  induction T generalizing d with
  | leaf _ => trivial
  | node q k ih =>
    cases d with
    | zero => exact False.elim h
    | succ d => exact fun a => ih a _ (h a)

theorem cache_depth (m : Q → Option A) (T : DTree Q A O) (d : ℕ) (h : T.DepthLE d) :
    (cache m T).DepthLE d := by
  induction T generalizing m d with
  | leaf _ => trivial
  | node q k ih =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      rw [cache]
      split
      · exact depth_step _ d (ih _ _ _ (h _))
      · exact fun a => ih a _ _ (h a)

theorem cached_error [Fintype A] [DecidableEq A] [Nonempty O]
    (T : DTree Q A O) (d D : ℕ) (hd : T.DepthLE d)
    (fee : Q → ℕ) (B : ℕ) (cap : budget fee (cache (fun _ => none) T) B)
    (good : Q → Finset A) (hne : ∀ q, (good q).Nonempty)
    (hgood : ∀ q, D * (univ.filter fun a => a ∉ good q).card ≤ fee q * Fintype.card A)
    (correct : O → Prop) (hcorrect : ∀ f : Q → A, (∀ q, f q ∈ good q) → correct (T.run f)) :
    D * (univ.filter fun v : Fin d → A =>
      ¬correct ((cache (fun _ => none) T).runSeq (List.ofFn v))).card ≤
        B * Fintype.card A ^ d := by
  apply budget_error _ d D (cache_depth _ T d hd) (cache_fresh _ T [] (by simp))
    fee B cap good hne hgood
  intro f hf
  rw [cache_run _ _ _ (by simp)]
  exact hcorrect f hf

end
end Om
