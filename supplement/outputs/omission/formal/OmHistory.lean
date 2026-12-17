import OmCore

/- The solver may distinguish two descriptions of the same verifier.
   Index each batch by the literal previous groups, without memoizing by
   the extensional surviving set. Only reached descriptions need be legal. -/
namespace Om
open Finset ListSearch SatGrid
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false

variable {G F : Type} [Field G] [Fintype G] [Field F] [Fintype F] [DecidableEq F]
variable {I : Type} [Fintype I] [DecidableEq I] [CountCode I] {n j r : ℕ}
local instance geq : DecidableEq (Cell G) := Classical.typeDecidableEq _

abbrev Trail (G : Type) := List (Finset (Cell G))

def remaining (φ : Word n → Bool) : Trail G → Finset (Word n)
  | [] => univ.filter fun x => φ x = true
  | d :: t => cut (graph G) (remaining φ t) d

def used : Trail G → Finset (Cell G)
  | [] => ∅
  | d :: t => used t ∪ d

theorem history_criterion (φ : Word n → Bool) (t : Trail G) (x : Word n) :
    x ∈ remaining φ t ↔ φ x = true ∧ ∀ d ∈ t, (graph G x ∩ d).Nonempty := by
  induction t with
  | nil => simp [remaining]
  | cons d t ih =>
    simp only [remaining,cut,mem_filter,ih,List.forall_mem_cons]
    tauto

def freshGroup (h : ℕ) (D : Trail G → I → Record (Cell G) n) (t : Trail G) :=
  stageGroup G (fun _ => D t) (counts h (fun _ => D t)) ∅ (used t)

def search (φ : Word n → Bool) (h : ℕ) (D : Trail G → I → Record (Cell G) n) :
    ℕ → Trail G → Bool
  | 0,t => singletonTest G φ (D t)
  | k+1,t => singletonTest G φ (D t) || search φ h D k (freshGroup h D t :: t)

def Fits (n q : ℕ) (t : Trail G) : Prop :=
  t.length ≤ q / (2*n^2) ∧ ∀ d ∈ t, d.card ≤ n^2

theorem search_iff (φ : Word n → Bool) (h : ℕ) (D : Trail G → I → Record (Cell G) n)
    (hn : 2 ≤ n) (hg : 64*n^5 ≤ Fintype.card G)
    (hi : Fintype.card I ≤ 2^h) (hh : h < n/1024)
    (ok : ∀ t, Fits n (Fintype.card G) t → ∃ i, D t i = truth (graph G) (remaining φ t)) :
    search φ h D (Fintype.card G / (2*n^2)) [] = true ↔ ∃ x, φ x = true := by
  let q := Fintype.card G
  have hn' : 0 < n := by omega
  have hq : 2*n ≤ q := by
    have u : n ≤ n^5 := by simpa using Nat.pow_le_pow_right hn' (by decide : 1 ≤ 5)
    dsimp [q]; omega
  have sound (k : ℕ) (t : Trail G) (acc : search φ h D k t = true) : ∃ x, φ x = true := by
    induction k generalizing t with
    | zero =>
      simp only [search,singletonTest,decide_eq_true_eq] at acc
      obtain ⟨_,_,hx⟩ := acc; exact ⟨_,hx⟩
    | succ k ih =>
      rw [search,Bool.or_eq_true] at acc
      rcases acc with acc|acc
      · simp only [singletonTest,decide_eq_true_eq] at acc
        obtain ⟨_,_,hx⟩ := acc; exact ⟨_,hx⟩
      · exact ih _ acc
  refine ⟨sound _ _,?_⟩
  intro sat
  by_contra no
  have bad (k : ℕ) (t : Trail G) (fit : Fits n q t)
      (size : t.length + k ≤ q/(2*n^2)) (cap : 2*((used t).card+k*n^2) ≤ q)
      (fail : search φ h D k t ≠ true) :
      Miss (graph G) univ q n (n^2) k (remaining φ t) (used t) := by
    have isolated (s : Trail G) (hs : Fits n q s) (he : singletonTest G φ (D s) ≠ true) :
        ¬Isolated (graph G) univ (remaining φ s) := by
      obtain ⟨i,heq⟩ := ok s hs
      have sub : remaining φ s ⊆ univ.filter fun x => φ x = true :=
        fun x hx => mem_filter.mpr ⟨mem_univ _,((history_criterion ..).mp hx).1⟩
      apply ListSearch.no_singleton _ sub (R := {D s i}) (by simp [heq])
      intro recd hr e hmem
      rw [mem_singleton.mp hr] at hmem
      exact he (decide_eq_true (show ∃ j u, φ ((D s j).2 u) = true from
        ⟨i,e,(mem_filter.mp hmem).2⟩))
    induction k generalizing t with
    | zero => exact .stop (isolated _ fit fail)
    | succ k ih =>
      rw [search,ne_eq,Bool.or_eq_true,not_or] at fail
      let R := retained G (D t)
      have hR : R.card < 2^(n/1024) :=
        ((card_le_univ _).trans hi).trans_lt (Nat.pow_lt_pow_right (by decide) hh)
      have hgrid : Fintype.card (Cell G) = q^2 := by rw [Fintype.card_prod,sq]
      have hd : DenseI (fun i => (D t i).1) (used t) (4*n) R :=
        denseI_grid _ _ hgrid hq (by omega) (fun _ hr => (mem_filter.mp hr).2)
      obtain ⟨hf,hs,ht⟩ := greedyA_hits _ _ (by omega : 0 < 4*n)
        (counts_approx h (fun _ => D t) hi ∅ (used t)) hd
        (by rw [show 256*(4*n)=1024*n by omega]; exact budgetA hn' hR)
      let d := freshGroup h D t
      change Disjoint (used t) d at hf
      change d.card ≤ n^2 at hs
      refine .step (isolated _ fit fail.1) (subset_univ _) hf hs ?_
        (ih (d :: t) ?_ ?_ ?_ fail.2)
      · intro large
        obtain ⟨i,heq⟩ := ok t fit
        have hr : i ∈ R := mem_filter.mpr ⟨mem_univ _,by rw [heq]; exact large⟩
        have hit := ht i hr
        change ((D t i).1 ∩ d).Nonempty at hit
        rw [heq] at hit
        exact hit
      · exact ⟨by rw [List.length_cons]; omega,List.forall_mem_cons.mpr ⟨hs,fit.2⟩⟩
      · rw [List.length_cons]; omega
      · rw [used]
        rw [Nat.succ_mul k] at cap
        have hu := card_union_le (used t) d
        omega
  have hs : (remaining φ ([] : Trail G)).Nonempty := by simpa [remaining,Finset.Nonempty]
  exact polynomial_no_miss G (le_refl n) hn hg _ hs
    (bad _ [] (by simp [Fits]) (by simp [q]) (by simpa [q,used] using (parameters n _ hn hg).1) no)

abbrev Responses (l : ℕ) := Trail (Small l) → ℕ → Finset (Large l) →
  Mat (width (wires l)) (space l) → Bits (width (wires l))

def fromHistory (l : ℕ) (φ : Word (2^l) → Bool) (e : Responses l) :=
  search φ (space l)
    (fun t => report (ordering l) ∘
      decode (2^(16*l)) (block l) (width (wires l)) (space l) (space l) (e t) (arity l))
    (Fintype.card (Small l)/(2*(2^l)^2)) []

theorem history_decides (l : ℕ) (hl : 512 ≤ l) (φ : Word (2^l) → Bool) (e : Responses l)
    (hc : ∀ t, Fits (2^l) (Fintype.card (Small l)) t → ∀ c U A, U.card = block l →
      Legal (query (slots l hl) (batch (ordering l) (remaining φ t)) c
        (hashReport (space l) U A)) (e t c U A)) :
    fromHistory l φ e = true ↔ ∃ x, φ x = true := by
  obtain ⟨_,hs,hj,hq,hm,hb,ha,hn,hg,hi,hh⟩ := numeric_budget l hl
  let D := fun t => report (ordering l) ∘
      decode (2^(16*l)) (block l) (width (wires l)) (space l) (space l) (e t) (arity l)
  refine search_iff φ (space l) D hn (by rw [small_size]; exact hg) ?_ hh ?_
  · rw [code_size,large_size l hl]; exact hi
  intro t fit
  obtain ⟨i,h⟩ := short_index (2^(16*l)) (block l) (width (wires l)) (space l) (space l)
    (actual (batch (ordering l) (remaining φ t))) (e t)
    (fun U hU A => census_exclusion (slots l hl) _ (hashReport (space l) U A) _ (hc t fit _ _ _ hU))
    hs hj (by rw [large_size l hl]; exact hq)
    (by rw [wires,width_eq l (by omega)]; rfl)
    (by rw [large_size l hl]; exact hm) (by rw [large_size l hl]; exact hb)
    (by rw [large_size l hl]; exact ha)
  exact ⟨i,by dsimp only [D,Function.comp_apply]; rw [h,batch_exact]⟩
end
end Om
