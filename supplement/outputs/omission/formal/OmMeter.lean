import OmAssignments
import OmDiagonal
import Mathlib.Data.List.ProdSigma

/- The finite-stage certificate uses only an integer estimate within one
   unit of 96 times acceptance. Equality of real numbers need not be
   decided. The search functions in this module are executable. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 1700

abbrev Page := Tape × Table
abbrev Meter := ℕ → Tape → Table → ℕ

def accurate (M : ClockQ) (g : Meter) :=
  ∀ n a y, |(g n a y : ℝ) - 96 * chance (M.tests n) a y| ≤ 1

def vote (g : Meter) (n : ℕ) (z : Page) : Bool :=
  if (vectors [false,true] n).all (fun x => !(z.1 ⟨n,x⟩)) then decide (50 ≤ g n z.1 z.2)
  else decide (g n z.1 z.2 ≤ 62)

theorem empty_vote (n : ℕ) (a : Tape) :
    (vectors [false,true] n).all (fun x => !(a ⟨n,x⟩)) = true ↔
      ∀ u : Word n, a ⟨n,u⟩ = false := by
  simp only [List.all_eq_true,Bool.not_eq_true']
  exact ⟨fun h x => h x (vectors_all _ (by intro z; cases z <;> simp) x),fun h x _ => h x⟩

theorem vote_sound {M : ClockQ} {g : Meter} (hg : accurate M g) (n : ℕ) (z : Page)
    (h : vote g n z = true) : lose (M.tests n) n z.1 z.2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hg n z.1 z.2)
  rw [vote] at h
  split at h
  · rename_i e
    have ht : 50 ≤ (g n z.1 z.2 : ℝ) := by exact_mod_cast of_decide_eq_true h
    exact Or.inl ⟨(empty_vote ..).mp e,by linarith⟩
  · rename_i e
    rw [empty_vote] at e
    push_neg at e
    obtain ⟨u,hu'⟩ := e
    have ht : (g n z.1 z.2 : ℝ) ≤ 62 := by exact_mod_cast of_decide_eq_true h
    exact Or.inr ⟨⟨u,by simpa using hu'⟩,by linarith⟩

theorem vote_complete {M : ClockQ} {g : Meter} (hg : accurate M g) (n : ℕ) (z : Page)
    (h : strongLoss (M.tests n) n z.1 z.2) : vote g n z = true := by
  obtain ⟨hl,hu⟩ := abs_le.mp (hg n z.1 z.2)
  rw [vote]
  rcases h with ⟨h,t⟩|⟨⟨x,h⟩,t⟩
  · rw [if_pos ((empty_vote ..).mpr h),decide_eq_true_eq]
    have ht : 50 ≤ (g n z.1 z.2 : ℝ) := by linarith
    exact_mod_cast ht
  · rw [if_neg (by rw [empty_vote]; intro he; exact Bool.noConfusion (h.symm.trans (he x))),
      decide_eq_true_eq]
    have ht : (g n z.1 z.2 : ℝ) ≤ 62 := by linarith
    exact_mod_cast ht

def guardThin (k : ℕ) (a : Tape) : Bool :=
  (allP k).all fun p => (allP k).all fun q =>
    decide (a p = true → a q = true → p.1 = q.1 → p = q)

theorem thin_iff (k : ℕ) (a : Tape) (ha : a ∈ allTapes k) :
    guardThin k a = true ↔ sparse a := by
  simp only [guardThin,List.all_eq_true,decide_eq_true_eq,allP_iff]
  constructor
  · intro h n u v hu hv
    have hn : n ≤ k := by
      by_contra! hn
      rw [tapes_blank _ _ ha _ hn] at hu
      contradiction
    simpa using h ⟨n,u⟩ hn ⟨n,v⟩ hn hu hv rfl
  · rintro h ⟨i,u⟩ _ ⟨j,v⟩ _ hu hv (he : i = j)
    subst j
    rw [h i u v hu hv]

def obey (k : ℕ) (z : Page) : Bool := (allD k).all fun c => validD z.1 c (z.2 c)

theorem obey_iff (k : ℕ) (z : Page) :
    obey k z = true ↔ ∀ c, sizeD c ≤ k → Legal (valueD z.1 c) (z.2 c) := by
  simp only [obey,List.all_eq_true,allD_iff,valid_iff]

def extendsPage (k : ℕ) (w z : Page) : Bool :=
  ((allP k).all fun p => decide (z.1 p = w.1 p)) &&
  ((allD k).all fun c => decide (z.2 c = w.2 c))

theorem extends_iff (k : ℕ) (w z : Page) :
    extendsPage k w z = true ↔ agreeTo k w.1 z.1 w.2 z.2 := by
  simp only [extendsPage,Bool.and_eq_true,List.all_eq_true,allP_iff,allD_iff,
    decide_eq_true_eq,agreeTo]

def firstGood {X : Type} (d : X) (f : X → Bool) : List X → X
  | [] => d
  | x::xs => if f x then x else firstGood d f xs

theorem first_spec {X : Type} (d : X) (f : X → Bool) (xs : List X)
    (h : ∃ x ∈ xs, f x = true) : firstGood d f xs ∈ xs ∧ f (firstGood d f xs) = true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [firstGood]
    split
    · exact ⟨by simp,by assumption⟩
    · rename_i hn
      obtain ⟨y,hy,hf⟩ := h
      rcases List.mem_cons.mp hy with rfl|ht
      · contradiction
      obtain ⟨a,b⟩ := ih ⟨_,ht,hf⟩
      exact ⟨List.mem_cons_of_mem _ a,b⟩

end
end Om
