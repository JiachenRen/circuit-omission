import OmCensus
import Nesting

/- Boolean circuits with shared intermediate wires. A serial composition
   computes its intermediate word once. A single query opcode can carry the
   level, description length, padded description, and output bit in its input. -/
namespace Om
open ListSearch
set_option maxHeartbeats 800000

inductive Net : ℕ → ℕ → Type
  | wires {n k} (route : Fin k → Fin n) : Net n k
  | constant {n k} (v : Word k) : Net n k
  | nand : Net 2 1
  | base (n : ℕ) : Net n 1
  | ask (n : ℕ) : Net n 1
  | serial {n k m} (f : Net n k) (g : Net k m) : Net n m
  | pair {n k m} (f : Net n k) (g : Net n m) : Net n (k+m)

abbrev Oracle := ∀ n, Word n → Bool
abbrev Macros := ∀ n, Net n 1

def ev (A B : Oracle) {n m} : Net n m → Word n → Word m
  | .wires p, x => x ∘ p
  | .constant v, _ => v
  | .nand, x => fun _ => !(x 0 && x 1)
  | .base k, x => fun _ => A k x
  | .ask k, x => fun _ => B k x
  | .serial f g, x => ev A B g (ev A B f x)
  | .pair f g, x => Fin.append (ev A B f x) (ev A B g x)

def cost {n m} : Net n m → ℕ
  | .wires _ => n+m+1
  | .constant _ => n+m+1
  | .nand => 4
  | .base r => r+2
  | .ask r => r+2
  | .serial f g => cost f + cost g + 1
  | .pair f g => cost f + cost g + 1

def baseOnly {n m} : Net n m → Prop
  | .ask _ => False
  | .serial f g | .pair f g => baseOnly f ∧ baseOnly g
  | _ => True

def inlineCalls (S : Macros) {n m} : Net n m → Net n m
  | .wires p => .wires p
  | .constant v => .constant v
  | .nand => .nand
  | .base r => .base r
  | .ask r => S r
  | .serial f g => .serial (inlineCalls S f) (inlineCalls S g)
  | .pair f g => .pair (inlineCalls S f) (inlineCalls S g)

theorem eliminates {n m} (S : Macros) (C : Net n m)
    (hS : ∀ r, r ≤ cost C → baseOnly (S r)) : baseOnly (inlineCalls S C) := by
  induction C with
  | ask r => exact hS r (by simp [cost])
  | serial f g ih jh | pair f g ih jh =>
    simp only [cost] at hS
    exact ⟨ih (fun r h => hS r (by omega)),jh (fun r h => hS r (by omega))⟩
  | _ => trivial

theorem inlining {n m} (A B R : Oracle) (S : Macros) (C : Net n m)
    (hS : ∀ r, r ≤ cost C → ∀ y, ev A R (S r) y = fun _ => B r y) (x : Word n) :
    ev A R (inlineCalls S C) x = ev A B C x := by
  induction C with
  | ask r => exact hS r (by simp [cost]) x
  | serial f g ih jh | pair f g ih jh =>
    simp only [cost] at hS
    simp only [inlineCalls,ev,ih (fun r h => hS r (by omega)),jh (fun r h => hS r (by omega))]
  | _ => rfl

theorem preserves_promise {n k} (A B R : Oracle) (S : Macros) (C : Net n k)
    (hS : ∀ r, r ≤ cost C → ∀ y, ev A R (S r) y = fun _ => B r y)
    (y : Bits k) :
    Legal (fun x i => if ev A R (inlineCalls S C) x i then 1 else 0) y ↔
    Legal (fun x i => if ev A B C x i then 1 else 0) y := by
  simp only [inlining A B R S C hS]

theorem inline_cost {n m} (S : Macros) (C : Net n m) (b : ℕ)
    (hS : ∀ r, r ≤ cost C → cost (S r) ≤ b) :
    cost (inlineCalls S C) ≤ cost C * (b+1) := by
  induction C with
  | ask r =>
    apply (hS r (by simp [cost])).trans
    simp only [cost]; nlinarith
  | serial f g ih jh | pair f g ih jh =>
    simp only [cost] at hS
    have hf := ih (fun r h => hS r (by omega))
    have hg := jh (fun r h => hS r (by omega))
    simp only [inlineCalls,cost]
    nlinarith
  | _ => simp only [inlineCalls,cost]; nlinarith

/-- With b a common bound for all raw queries, first compile lower gates,
    then choose amplification for those expanded descriptions, then build
    the next macro. The cost function takes the raw bound, the expanded
    bound, and the reliability parameter. -/
def ledger (build : ℕ → ℕ → ℕ → ℕ) (b t : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let prev := ledger build b t i
    let v := b*(prev+1)
    max prev (build b v (v+t+4))

theorem ledger_bound (build : ℕ → ℕ → ℕ → ℕ) (b t i : ℕ) {n k}
    (C : Net n k) (hc : cost C ≤ b) (S : Macros)
    (hS : ∀ r, r ≤ b → cost (S r) ≤ ledger build b t i) :
    let v := b*(ledger build b t i + 1)
    cost (inlineCalls S C) ≤ v ∧ build b v (v+t+4) ≤ ledger build b t (i+1) ∧
      ledger build b t i ≤ ledger build b t (i+1) := by
  refine ⟨(inline_cost S C _ (fun r hr => hS r (hr.trans hc))).trans
    (Nat.mul_le_mul_right _ hc),?_,?_⟩
  · rw [ledger]; exact le_max_right _ _
  · rw [ledger]; exact le_max_left _ _

/-- A polynomial majorant with natural coefficients. -/
inductive Poly : (ℕ → ℕ) → Prop where
  | input : Poly id
  | const (c : ℕ) : Poly (fun _ => c)
  | plus {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | times {f g} : Poly f → Poly g → Poly (fun n => f n * g n)
  | bound {f g} : (∀ n, f n ≤ g n) → Poly g → Poly f

/-- A fixed-depth expansion preserves polynomial bounds, including when the
    size needed for the next amplifier depends on the previous macro size. -/
theorem ledger_poly (build : ℕ → ℕ → ℕ → ℕ) (b t : ℕ → ℕ)
    (hb : Poly b) (ht : Poly t)
    (hp : ∀ u v w, Poly u → Poly v → Poly w → Poly (fun n => build (u n) (v n) (w n)))
    (depth : ℕ) : Poly (fun n => ledger build (b n) (t n) depth) := by
  induction depth with
  | zero => exact Poly.const 0
  | succ i ih =>
    have hv := Poly.times hb (Poly.plus ih (Poly.const 1))
    apply Poly.bound _ (Poly.plus ih (hp _ _ _ hb hv (Poly.plus (Poly.plus hv ht) (Poly.const 4))))
    intro n
    rw [ledger]
    exact max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Om
