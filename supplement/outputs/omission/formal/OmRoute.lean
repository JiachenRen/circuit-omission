import OmCompiler

/- Multiplex all oracle lengths on actual Boolean wires. The unselected
   gates can have arbitrary total answers. No control branching on an
   unknown input occurs in the circuit builder. -/
namespace Om
open ListSearch
set_option maxHeartbeats 1400000
variable {w : ℕ}

def gate2 (f g : Net w 1) : Net w 1 := .serial (.pair f g) .nand

def invBit (f : Net w 1) : Net w 1 :=
  .serial f (.serial (.wires (fun _ => (0 : Fin 1))) .nand)

def switchBit (c f g : Net w 1) : Net w 1 :=
  gate2 (gate2 c f) (gate2 (invBit c) g)

theorem gate2_eq (a b : Oracle) (f g : Net w 1) (x : Word w) (i : Fin 1) :
    ev a b (gate2 f g) x i = !(ev a b f x 0 && ev a b g x 0) := by
  simp [gate2,ev,Fin.append,Fin.addCases]
  rfl

theorem switch_eq (a b : Oracle) (c f g : Net w 1) (x : Word w) (i : Fin 1) :
    ev a b (switchBit c f g) x i = if ev a b c x 0 then ev a b f x 0 else ev a b g x 0 := by
  have hi : ev a b (invBit c) x 0 = !(ev a b c x 0) := by
    simp [invBit,ev]
  simp only [switchBit,gate2_eq,hi]
  cases ev a b c x 0 <;> simp

theorem switch_cost (c f g : Net w 1) :
    cost (switchBit c f g) = 2 * cost c + cost f + cost g + 28 := by
  simp only [switchBit,gate2,invBit,cost]
  omega

def route (sel : ℕ → Net w 1) (arg : ∀ i, Net w i) : ℕ → Net w 1
  | 0 => .constant (fun _ => false)
  | k+1 => switchBit (sel k) (.serial (arg k) (.ask k)) (route sel arg k)

theorem route_exact (sel : ℕ → Net w 1) (arg : ∀ i, Net w i) (a b : Oracle) (x : Word w)
    (k len : ℕ) (h : ∀ i, i < k → (ev a b (sel i) x 0 = true ↔ i = len)) (j : Fin 1) :
    ev a b (route sel arg k) x j = if len < k then b len (ev a b (arg len) x) else false := by
  induction k generalizing j with
  | zero => simp [route,ev]
  | succ k ih =>
    rw [route,switch_eq]
    by_cases he : k = len
    · subst len
      rw [if_pos ((h k (by omega)).mpr rfl),if_pos (by omega)]
      rfl
    · rw [if_neg (mt (h k (by omega)).mp he),ih (fun i hi => h i (by omega))]
      simp only [show len < k+1 ↔ len < k by omega]

theorem route_cost (sel : ℕ → Net w 1) (arg : ∀ i, Net w i) (k M : ℕ)
    (h : ∀ i, i < k → cost (sel i) ≤ M ∧ cost (arg i) ≤ M) :
    cost (route sel arg k) ≤ w+2 + k*(3*M+k+31) := by
  induction k with
  | zero => simp [route,cost,add_assoc]
  | succ k ih =>
    rw [route,switch_cost,cost,cost]
    have hi := ih (fun i hi => h i (by omega))
    obtain ⟨ha,hb⟩ := h k (by omega)
    nlinarith

/-- Time slices retain the complete configuration, including bit answers. -/
def unroll (delta : Net w w) : ℕ → Net w w
  | 0 => .wires id
  | t+1 => .serial (unroll delta t) delta

theorem unroll_exact (a b : Oracle) (delta : Net w w) (t : ℕ) (x : Word w) :
    ev a b (unroll delta t) x = (ev a b delta)^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [unroll,ev,ih,Function.iterate_succ_apply']

theorem unroll_cost (delta : Net w w) (t : ℕ) :
    cost (unroll delta t) = 2*w+1 + t*(cost delta+1) := by
  induction t with
  | zero => simp [unroll,cost,two_mul]
  | succ t ih => rw [unroll,cost,ih]; ring

end Om
