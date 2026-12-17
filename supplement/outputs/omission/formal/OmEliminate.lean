import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/- Constructive homogeneous elimination. A column is a vector in the
   original variable space. Each row kills at most one active column. -/
namespace Om
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I]

def reduceCols (r : (I → F) → F) (C : I → I → F) (p i : I) : I → F :=
  C i - (r (C i) / r (C p)) • C p

def elim (R : J → (I → F) → F) : List J → List I → (I → I → F) → (I → F)
  | [],active,C => match active with
    | [] => 0
    | i::_ => C i
  | j::js,active,C =>
    match active.find? (fun i => decide (R j (C i) ≠ 0)) with
    | none => elim R js active C
    | some p => elim R js (active.erase p) (reduceCols (R j) C p)

def linRows (R : J → (I → F) → F) :=
  ∀ j u v (a : F), R j (u - a • v) = R j u - a * R j v

theorem elim_ok (R : J → (I → F) → F) (lin : linRows R)
    (js : List J) (active : List I) (C : I → I → F)
    (h : js.length < active.length) (nd : active.Nodup)
    (idC : ∀ i ∈ active, ∀ t ∈ active, C i t = if i = t then 1 else 0)
    (done : J → Prop) (prev : ∀ j, done j → ∀ i ∈ active, R j (C i) = 0) :
    elim R js active C ≠ 0 ∧ ∀ j, done j ∨ j ∈ js → R j (elim R js active C) = 0 := by
  induction js generalizing active C done with
  | nil =>
    cases active with
    | nil => simp at h
    | cons i is =>
      simp only [elim]
      refine ⟨fun he => ?_,fun j hj => prev j (by simpa using hj) i (by simp)⟩
      have hi := idC i (by simp) i (by simp)
      simp [he] at hi
  | cons j js ih =>
    suffices aux : ∀ (bs : List I) (B : I → I → F),
        js.length < bs.length → bs.Nodup →
        (∀ i ∈ bs, ∀ t ∈ bs, B i t = if i = t then 1 else 0) →
        (∀ l, done l → ∀ i ∈ bs, R l (B i) = 0) →
        (∀ i ∈ bs, R j (B i) = 0) →
        elim R js bs B ≠ 0 ∧ ∀ l, done l ∨ l ∈ j::js → R l (elim R js bs B) = 0 by
      rw [elim]
      split
      · rename_i hf
        refine aux active C (by simp at h; omega) nd idC prev ?_
        simpa using List.find?_eq_none.mp hf
      · rename_i p hf
        have hp := List.mem_of_find?_eq_some hf
        have nz : R j (C p) ≠ 0 := of_decide_eq_true (List.find?_eq_some.mp hf).1
        have sub := List.erase_subset p active
        refine aux _ _ ?_ (nd.erase p) ?_ ?_ ?_
        · rw [List.length_erase_of_mem hp]
          simp only [List.length_cons] at h
          omega
        · intro i hi t ht
          have hne : p ≠ t := fun he => nd.not_mem_erase (he.symm ▸ ht)
          simp [reduceCols,idC _ (sub hi) _ (sub ht),idC p hp _ (sub ht),hne]
        · intro l hl i hi
          rw [reduceCols,lin,prev _ hl _ (sub hi),prev _ hl _ hp,mul_zero,sub_zero]
        · intro i _
          rw [reduceCols,lin,div_mul_cancel₀ _ nz,sub_self]
    intro bs B hs ns ids ps zs
    have a := ih bs B hs ns ids (fun l => done l ∨ l = j) (by
      rintro l (hl|rfl)
      · exact ps l hl
      · exact zs)
    simpa only [List.mem_cons,or_assoc] using a

def kernelVec (R : J → (I → F) → F) (rows : List J) (cols : List I) : I → F :=
  elim R rows cols fun i t => if i = t then 1 else 0

theorem kernel_ok (R : J → (I → F) → F) (lin : linRows R)
    (rows : List J) (cols : List I) (h : rows.length < cols.length) (nd : cols.Nodup) :
    kernelVec R rows cols ≠ 0 ∧ ∀ j ∈ rows, R j (kernelVec R rows cols) = 0 := by
  simpa [kernelVec] using elim_ok R lin rows cols (fun i t => if i = t then 1 else 0) h nd
    (fun _ _ _ _ => rfl) (fun _ => False) (by simp)

end Om
