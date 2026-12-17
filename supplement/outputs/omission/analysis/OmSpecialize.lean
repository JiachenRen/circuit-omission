import OmOccurrences

/- A body uses two groups of wires. The parameter word is already known
   to the current caller but might itself be on wires. Only the new guess
   is left free. A change of parameter changes no transition or address. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 350000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
section

def bindLoad (x : Word e) : Initial (e+n) → Initial n
  | .num b => .num b
  | .copy i => Fin.addCases (fun j => .num (x j)) Initial.copy i

def specialize (p : Engine (e+n)) (x : Word e) : Engine n where
  width := p.width
  ticks := p.ticks
  load := fun i => bindLoad x (p.load i)
  cells := p.cells
  output := p.output

theorem bindLoad_ok (x : Word e) (y : Word n) (u : Initial (e+n)) :
    initValue y (bindLoad x u) = initValue (Fin.append x y) u := by
  cases u with
  | num => rfl
  | copy i =>
    refine Fin.addCases (fun u => ?_) (fun v => ?_) i
    · simp [bindLoad,initValue]
    · simp [bindLoad,initValue]

theorem specialize_ok (p : Engine (e+n)) (x : Word e) (y : Word n) (a b : Oracle) :
    execute a b (specialize p x) y = execute a b p (Fin.append x y) := by
  have eq : (fun i => initValue y (bindLoad x (p.load i))) =
      (fun i => initValue (Fin.append x y) (p.load i)) :=
    funext fun i => bindLoad_ok _ _ _
  change ((tick a b p)^[p.ticks] (fun i => initValue y (bindLoad x (p.load i)))) p.output = _
  rw [eq]
  rfl

theorem specialized_test (a : Oracle) {R : Type} [Fintype R]
    (L : Layer (resize l) R a t) (p : Engine (e + guess l)) (r : R)
    (hl : 2^512 ≤ l) (hc : capacity L (clockCost l p.width p.ticks))
    (hg : ¬violates (stage L) r) (x : Word e) :
    machineTest L (specialize p x) r hl = true ↔
      ∃ w, execute a L.prev p (Fin.append x w) = true := by
  rw [machineTest_iff L (specialize (n := guess l) p x) r hl hc hg]
  simp only [specialize_ok]

/-- Each output of a description printer is either a literal or a copy of
    one parameter bit. The list order is the order in the actual query. -/
abbrev PrintPlan (e : ℕ) := List (Initial e)
def putBits (x : Word e) (u : PrintPlan e) := u.map (initValue x)
def fixedBits (s : StreamB) : PrintPlan e := s.map Initial.num

theorem put_fixed (x : Word e) (s : StreamB) : putBits x (fixedBits s) = s := by
  induction s with
  | nil => rfl
  | cons b t ih => exact congrArg (List.cons b) ih

theorem put_append (x : Word e) (p q : PrintPlan e) :
    putBits x (p++q) = putBits x p ++ putBits x q := by simp [putBits]

theorem put_length (x : Word e) (u : PrintPlan e) :
    (putBits x u).length = u.length := by simp [putBits]

def wirePrinter (u : PrintPlan e) : Net e u.length :=
  columns u.length fun i => initGate (u.get i)

theorem printer_ok (a b : Oracle) (x : Word e) (u : PrintPlan e) :
    List.ofFn (ev a b (wirePrinter u) x) = putBits x u := by
  have hh : ev a b (wirePrinter u) x = fun i => initValue x (u.get i) := by
    funext i
    rw [wirePrinter,columns_eq]
    cases u.get i <;> rfl
  rw [hh]
  change List.ofFn (initValue x ∘ u.get) = _
  rw [← List.map_ofFn,List.ofFn_get]
  rfl

theorem printer_cost (u : PrintPlan e) :
    cost (wirePrinter u) ≤ e+1+u.length*(e+3) := by
  apply columns_bound _ (e+2)
  intro i
  change cost (initGate (u.get i)) ≤ e+2
  cases u.get i <;> simp [initGate,col,cost,add_assoc]

/-- A recipe carries the post-inlining bytes. The function in its type is
    the specification. The data is just a concrete list. -/
structure Prints (S : Macros) (F : Word e → Net n k) where
  plan : PrintPlan e
  exactBytes : ∀ x, putBits x plan = encodeNet (inlineCalls S (F x))

namespace Prints
variable {S : Macros} {F : Word e → Net n k}

def fixed (S : Macros) (C : Net n k) : Prints (e := e) S (fun _ => C) :=
  ⟨fixedBits (encodeNet (inlineCalls S C)),fun x => put_fixed x _⟩

def seq {G : Word e → Net k j} (p : Prints S F) (q : Prints S G) :
    Prints S (fun x => .serial (F x) (G x)) :=
  ⟨fixedBits (unary 5) ++ p.plan ++ q.plan,by
    intro x
    simp only [put_append,put_fixed,p.exactBytes,q.exactBytes,inlineCalls,encodeNet]⟩

def pair {G : Word e → Net n j} (p : Prints S F) (q : Prints S G) :
    Prints S (fun x => .pair (F x) (G x)) :=
  ⟨fixedBits (unary 6) ++ p.plan ++ q.plan,by
    intro x
    simp only [put_append,put_fixed,p.exactBytes,q.exactBytes,inlineCalls,encodeNet]⟩

def many : (j : ℕ) → (A : Word e → Fin j → Net n 1) →
    (∀ i, Prints S (fun x => A x i)) → Prints S (fun x => columns j (A x))
  | 0,_,_ => fixed S (.constant (fun _ => false))
  | j+1,A,h => pair (many j (fun x i => A x (Fin.castAdd 1 i))
      (fun i => h (Fin.castAdd 1 i))) (h (Fin.last j))

def gate {C D : Word e → Net n 1} (p : Prints S C) (q : Prints S D) :
    Prints S (fun x => gate2 (C x) (D x)) := (p.pair q).seq (fixed S .nand)

def inv {C : Word e → Net n 1} (p : Prints S C) :
    Prints S (fun x => invBit (C x)) :=
  p.seq (fixed S (.serial (.wires (fun _ => (0 : Fin 1))) .nand))

def conj {C D : Word e → Net n 1} (p : Prints S C) (q : Prints S D) :
    Prints S (fun x => andNet (C x) (D x)) := (p.gate q).inv

def switch {C D G : Word e → Net n 1} (p : Prints S C) (q : Prints S D) (u : Prints S G) :
    Prints S (fun x => switchBit (C x) (D x) (G x)) :=
  (p.gate q).gate (p.inv.gate u)

def input (S : Macros) (j : Fin e) :
    Prints (n := n) (k := 1) S (fun x => .constant (fun _ => x j)) :=
  ⟨fixedBits (unary 1 ++ unary n ++ unary 1) ++ [.copy j],by
    intro x
    rw [put_append,put_fixed]
    rfl⟩

def loadBit (S : Macros) (u : Initial (e+n)) :
    Prints S (fun x : Word e => initGate (bindLoad (n := n) x u)) :=
  match u with
  | .num b => fixed S (.constant (fun _ => b))
  | .copy i => by
      refine Fin.addCases (motive := fun i => Prints S
        (fun x : Word e => initGate (bindLoad (n := n) x (.copy i)))) ?_ ?_ i
      · intro j
        simp only [bindLoad,Fin.addCases_left,initGate]
        exact input _ _
      · intro j
        simp only [bindLoad,Fin.addCases_right,initGate]
        exact fixed S (col j)

def run (S : Macros) (p : Engine (e+n)) :
    Prints S (fun x : Word e => compileEngine (n := n) (specialize p x)) :=
  (many p.width (fun x i => initGate (bindLoad (n := n) x (p.load i)))
    (fun i => loadBit S (p.load i))).seq
    (fixed S (.serial (unroll (columns p.width (fun i => nextGate (p.cells i))) p.ticks) (col p.output)))

end Prints

end
end Om
