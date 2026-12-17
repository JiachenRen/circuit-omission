import OmBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Ring

/- Black-box use of abundant answers: random answers already work with high probability. -/
namespace Om
open Finset
open scoped Classical

/-- An adaptive procedure making queries in `Q`, receiving answers in `A`, with output in `O`. -/
inductive DTree (Q A O : Type) where
  | leaf : O → DTree Q A O
  | node : Q → (A → DTree Q A O) → DTree Q A O

namespace DTree
variable {Q A O : Type}

/-- Run with an answer function. -/
def run (f : Q → A) : DTree Q A O → O
  | leaf o => o
  | node q k => run f (k (f q))

/-- Run answering the successive queries with a list of answers. -/
noncomputable def runSeq [Nonempty O] : DTree Q A O → List A → O
  | leaf o, _ => o
  | node _ k, a :: as => runSeq (k a) as
  | node _ _, [] => Classical.arbitrary O

/-- Depth bound. -/
def DepthLE : DTree Q A O → ℕ → Prop
  | leaf _, _ => True
  | node _ _, 0 => False
  | node _ k, d + 1 => ∀ a, DepthLE (k a) d

/-- The queries asked along a path are pairwise distinct. -/
def NoRepeat (seen : List Q) : DTree Q A O → Prop
  | leaf _ => True
  | node q k => q ∉ seen ∧ ∀ a, NoRepeat (q :: seen) (k a)

end DTree

def budget {Q A O : Type} (fee : Q → ℕ) : DTree Q A O → ℕ → Prop
  | .leaf _,_ => True
  | .node q k,m => fee q ≤ m ∧ ∀ a, budget fee (k a) (m-fee q)

theorem budget_error {Q A O : Type} [Fintype A] [DecidableEq A] [Nonempty O]
    (T : DTree Q A O) (d D : ℕ) (hd : T.DepthLE d) (hnr : T.NoRepeat [])
    (fee : Q → ℕ) (B : ℕ) (cap : budget fee T B)
    (good : Q → Finset A) (hne : ∀ q, (good q).Nonempty)
    (hgood : ∀ q, D * (univ.filter fun a => a ∉ good q).card ≤ fee q * Fintype.card A)
    (correct : O → Prop) (hcorrect : ∀ f : Q → A, (∀ q, f q ∈ good q) → correct (T.run f)) :
    D * (univ.filter fun as : Fin d → A => ¬ correct (T.runSeq (List.ofFn as))).card
      ≤ B * Fintype.card A ^ d := by
  classical
  choose g hg using hne
  let bad (T : DTree Q A O) (d : ℕ) := (univ.filter fun as : Fin d → A =>
      ¬correct (T.runSeq (List.ofFn as))).card
  have aux (d : ℕ) (T : DTree Q A O) (seen : List Q) (g : Q → A)
      (hg : ∀ q, g q ∈ good q) (ht : T.DepthLE d) (hn : T.NoRepeat seen) (B : ℕ) (hb : budget fee T B)
      (hc : ∀ f : Q → A, (∀ q, f q ∈ good q) → (∀ q ∈ seen, f q = g q) → correct (T.run f)) :
      D * bad T d ≤ B * Fintype.card A ^ d := by
    induction T generalizing d seen g B with
    | leaf o =>
      have h : correct o := hc g hg (fun _ _ => rfl)
      simp [bad,DTree.runSeq,h]
    | node q k ih =>
      cases d with
      | zero => exact False.elim ht
      | succ d =>
        rw [DTree.NoRepeat] at hn
        rw [DTree.DepthLE] at ht
        rw [budget] at hb
        let N := Fintype.card A
        have step (a : A) : D * bad (k a) d ≤ (B-fee q)*N^d +
            if a ∉ good q then D*N^d else 0 := by
          by_cases ha : a ∈ good q
          · rw [if_neg (not_not.mpr ha),add_zero]
            let g' := fun x => if x = q then a else g x
            have hg' (x : Q) : g' x ∈ good x := by
              by_cases hx : x = q
              · subst x; simpa [g'] using ha
              · simpa [g',hx] using hg x
            apply ih a d (q :: seen) g' hg' (ht a) (hn.2 a) _ (hb.2 a)
            intro f hf hs
            have eq : f q = a := by simpa [g'] using hs q (by simp)
            have h := hc f hf (by
              intro x hx
              have hxq : x ≠ q := fun he => hn.1 (he ▸ hx)
              simpa [g',hxq] using hs x (List.mem_cons_of_mem q hx))
            rwa [DTree.run,eq] at h
          · rw [if_pos ha]
            apply le_add_left
            apply Nat.mul_le_mul_left
            dsimp [bad]
            apply (card_le_univ _).trans
            rw [Fintype.card_fun,Fintype.card_fin]
        have eq : bad (.node q k) (d+1) = ∑ a, bad (k a) d := by
          simp only [bad,card_filter]
          rw [← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => A)), Fintype.sum_prod_type]
          apply sum_congr rfl
          intro a _
          apply sum_congr rfl
          intro t _
          simp [List.ofFn_succ,Fin.consEquiv,DTree.runSeq]
        rw [eq,mul_sum]
        apply (sum_le_sum (fun a _ => step a)).trans
        rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_univ]
        calc
          _ = N*((B-fee q)*N^d) + (D*(univ.filter fun x => x ∉ good q).card)*N^d := by
            dsimp [N]; ring
          _ ≤ N*((B-fee q)*N^d) + fee q*N*N^d := Nat.add_le_add_left (Nat.mul_le_mul_right _ (hgood q)) _
          _ = _ := by
            dsimp [N]
            have ht := Nat.sub_add_cancel hb.1
            have he := congrArg (fun x => x * Fintype.card A ^ (d+1)) ht
            dsimp only at he
            rw [← he,pow_succ]
            ring
  exact aux d T [] g hg hd hnr B cap (fun f hf _ => hcorrect f hf)

/-- **Black-box observation.** If a non-repeating procedure of depth `d` is correct for every
    legal answer function, then answering each query with an independent uniform answer
    errs on at most a `d/D` fraction of answer sequences, where each query's illegal answers
    have density at most `1/D`. -/
theorem blackbox_error {Q A O : Type} [Fintype A] [DecidableEq A] [Nonempty O]
    (T : DTree Q A O) (d D : ℕ) (hd : T.DepthLE d) (hnr : T.NoRepeat [])
    (good : Q → Finset A) (hne : ∀ q, (good q).Nonempty)
    (hgood : ∀ q, D * (univ.filter fun a => a ∉ good q).card ≤ Fintype.card A)
    (correct : O → Prop) (hcorrect : ∀ f : Q → A, (∀ q, f q ∈ good q) → correct (T.run f)) :
    D * (univ.filter fun as : Fin d → A => ¬ correct (T.runSeq (List.ofFn as))).card
      ≤ d * Fintype.card A ^ d := by
  apply budget_error T d D hd hnr (fun _ => 1) d _ good hne _ correct hcorrect
  · clear hnr hcorrect
    induction T generalizing d with
    | leaf _ => trivial
    | node q k ih =>
      cases d with
      | zero => exact False.elim hd
      | succ d => exact ⟨Nat.succ_pos _,fun a => ih a d (hd a)⟩
  · simpa using hgood

end Om
