import OmHistory
import OmWitness

/- Typed syntax for bounded quantifier nesting. Deterministic continuation
   and finite tabulation do not add a level. Their running time is separate.
   The only operation here which allocates a new level is 'question'. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

inductive Short (b : ℕ) : ℕ → Type → Type 1
  | ret {d X} (x : X) : Short b d X
  | seq {d X Y} (p : Short b d X) (q : X → Short b d Y) : Short b d Y
  | tab {d X Y} [Fintype X] (p : X → Short b d Y) : Short b d (X → Y)
  | up {d X} (p : Short b d X) : Short b (d+1) X
  | question {d} (p : Word b → Short b d Bool) : Short b (d+1) Bool

abbrev Dispatch (b : ℕ) := ℕ → (Word b → Bool) → Bool
variable {b d : ℕ} {X Y : Type}

def interp (S : Dispatch b) : {d : ℕ} → {X : Type} → Short b d X → X
  | _,_,.ret x => x
  | _,_,.seq p q => interp S (q (interp S p))
  | _,_,@Short.tab _ _ _ _ _ p => fun x => interp S (p x)
  | _,_,.up p => interp S p
  | d+1,_,.question p => S d (fun x => interp S (p x))

def correctTo (S : Dispatch b) (d : ℕ) :=
  ∀ i, i < d → ∀ p, S i p = true ↔ ∃ x, p x = true

theorem below {S : Dispatch b} (h : correctTo S (d+1)) : correctTo S d :=
  fun i hi => h i (by omega)

def after (p : Short b d X) (f : X → Y) : Short b d Y := .seq p (fun x => .ret (f x))

theorem interp_after (S : Dispatch b) (p : Short b d X) (f : X → Y) :
    interp S (after p f) = f (interp S p) := by rw [after,interp,interp]

def quantify [Fintype X] (p : X → Short b d Bool) : Short b (d+1) Bool :=
  .question fun w =>
    let a := (Fintype.equivFin (Word b) w).val
    if h : a < Fintype.card X then p ((Fintype.equivFin X).symm ⟨a,h⟩) else .ret false

theorem quantify_iff [Fintype X] {S : Dispatch b} (h : correctTo S (d+1))
    (p : X → Short b d Bool) (hx : Fintype.card X ≤ 2^b) :
    interp S (quantify p) = true ↔ ∃ x, interp S (p x) = true := by
  rw [quantify,interp,h _ (by omega)]
  constructor
  · rintro ⟨w,hw⟩
    dsimp only at hw
    split at hw
    · exact ⟨_,hw⟩
    · simp [interp] at hw
  · rintro ⟨x,hx'⟩
    let i := Fintype.equivFin X x
    have hb : Fintype.card X ≤ Fintype.card (Word b) := by simpa [Word,Fintype.card_fun] using hx
    refine ⟨(Fintype.equivFin (Word b)).symm (Fin.castLE hb i),?_⟩
    simp [i,hx']

def forEvery [Fintype X] (p : X → Short b d Bool) : Short b (d+1) Bool :=
  after (quantify fun i => after (p i) Bool.not) Bool.not

theorem forEvery_iff [Fintype X] {S : Dispatch b} (h : correctTo S (d+1))
    (p : X → Short b d Bool) (hx : Fintype.card X ≤ 2^b) :
    interp S (forEvery p) = true ↔ ∀ x, interp S (p x) = true := by
  rw [forEvery,interp_after,Bool.not_eq_true',← Bool.not_eq_true,quantify_iff h _ hx]
  simp [interp_after]

end
end Om
