import OmPorts
import OmAllowance

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- Adapter circuits are ordinary base circuits. No implementation of a
   short predicate, answer to it, or circuit selected by a ticket is an
   input. The same read lane is used at every prefix of its input size. -/
variable {a : Oracle} {r W B : ℕ}
def silent : Oracle := fun _ _ => false

structure GateKit (a : Oracle) (read : Word n → Fin r → Bool)
    (fold : Word n → Word r → Bool) (W : ℕ) where
  readBit : Fin r → Net n 1
  reduce : Net (n+r) 1
  plain : ∀ i, baseOnly (readBit i)
  direct : baseOnly reduce
  small : ∀ i, cost (readBit i) ≤ W
  size : cost reduce ≤ W
  fetch : ∀ i x, ev a silent (readBit i) x 0 = read x i
  finish : ∀ x, ev a silent reduce x 0 = fold (fun i => x (Fin.castAdd r i))
      (fun j => x (Fin.natAdd n j))

variable {read : Word n → Fin r → Bool} {fold : Word n → Word r → Bool}
  (G : GateKit a read fold W)

def expandPort (G : GateKit a read fold W) : Macros :=
  fun k => if h : n ≤ k then
    if hr : k-n < r then
      .serial (.wires (Fin.castLE h)) (G.readBit ⟨k-n,hr⟩)
    else if hx : n+r = k then
      .serial (.wires (Fin.castLE hx.le)) G.reduce
    else .constant (fun _ => false)
    else .constant (fun _ => false)

/-- A macro has to be provided even when the length cannot be issued
    on a live path. Declared input wires of such macros are charged. -/
theorem total_ports (G : GateKit a read fold W) (B Z : ℕ) (hw : n+r+W ≤ Z) :
    implements a (prefixPort read fold) (expandPort G) B (portAllowance B Z) := by
  intro k hk
  rw [expandPort]
  by_cases h : n ≤ k
  · rw [dif_pos h]
    by_cases hr : k-n < r
    · rw [dif_pos hr]
      refine ⟨⟨trivial,G.plain _⟩,?_,?_⟩
      · have := G.small ⟨k-n,hr⟩
        rw [cost,cost,portAllowance]
        omega
      · intro x
        funext j
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp only [prefixPort,dif_pos h,dif_pos hr,ev,Function.comp_def]
        exact G.fetch ..
    · rw [dif_neg hr]
      by_cases e : n+r = k
      · subst k
        rw [dif_pos rfl]
        refine ⟨⟨trivial,G.direct⟩,?_,?_⟩
        · have := G.size
          rw [cost,cost,portAllowance]
          omega
        · intro x
          funext j
          obtain rfl : j = 0 := Subsingleton.elim _ _
          simp only [prefixPort,dif_pos h,dif_neg hr,dif_pos rfl,ev,Function.comp_def]
          exact G.finish x
      · rw [dif_neg e]
        exact ⟨trivial,by rw [cost,portAllowance]; omega,by
          intro x; simp only [ev,prefixPort,dif_pos h,dif_neg hr,dif_neg e]⟩
  · rw [dif_neg h]
    exact ⟨trivial,by rw [cost,portAllowance]; omega,by
      intro x; simp only [ev,prefixPort,dif_neg h]⟩

theorem padding_required {k j : ℕ} (C : Net k j) : k ≤ cost C := by
  induction C with
  | serial f g h _ => rw [cost]; omega
  | pair f g _ _ => rw [cost]; omega
  | _ => rw [cost]; omega

theorem macro_floor {b : Oracle} {M : Macros} (h : implements a b M B W) : 2*B ≤ W :=
  (padding_required _).trans (h _ le_rfl).2.1

end
end Om
