import OmExecution

/- A finite-register transition compiler. In one tick each cell reads
   the old state and updates simultaneously. A variable-width query
   issues all prefixes and returns the longest one whose flag is set.
   Unused oracle results do not affect this selection. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 1650
variable {w n : ℕ}

inductive Initial (n : ℕ)
  | num (b : Bool)
  | copy (i : Fin n)

def initValue (x : Word n) : Initial n → Bool
  | .num b => b
  | .copy i => x i

def initGate : Initial n → Net n 1
  | .num b => .constant (fun _ => b)
  | .copy i => col i

structure Bus (w : ℕ) where
  prior : Bool
  sel : Fin (w+1) → Fin w
  send : Fin w → Fin w

def busValue (a b : Oracle) (B : Bus w) (x : Word w) : ∀ k, k ≤ w+1 → Bool
  | 0,_ => false
  | k+1,h =>
    if x (B.sel ⟨k,by omega⟩) then
      (if B.prior then b else a) k (fun i => x (B.send (Fin.castLE (by omega) i)))
    else busValue a b B x k (by omega)

def busGate (B : Bus w) : ∀ k, k ≤ w+1 → Net w 1
  | 0,_ => .constant (fun _ => false)
  | k+1,h =>
    switchBit (col (B.sel ⟨k,by omega⟩))
      (.serial (.wires (fun i : Fin k => B.send (Fin.castLE (by omega) i)))
        (if B.prior then .ask k else .base k))
      (busGate B k (by omega))

theorem bus_exact (a b : Oracle) (B : Bus w) (x : Word w) (k : ℕ) (h : k ≤ w+1) :
    ev a b (busGate B k h) x 0 = busValue a b B x k h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [busGate,busValue,switch_eq,ih]
    cases B.prior <;> rfl

theorem bus_cost (B : Bus w) (k : ℕ) (h : k ≤ w+1) :
    cost (busGate B k h) ≤ w+2 + k*(5*w+36) := by
  induction k with
  | zero => simp [busGate,cost,add_assoc]
  | succ k ih =>
    have := ih (by omega)
    rw [busGate,switch_cost,cost,cost,col,cost,Nat.succ_mul k]
    split <;> rw [cost] <;> omega

inductive Update (w : ℕ)
  | num (b : Bool)
  | copy (i : Fin w)
  | nand (i j : Fin w)
  | mux (i j k : Fin w)
  | query (B : Bus w)

def updateBit (a b : Oracle) (x : Word w) : Update w → Bool
  | .num t => t
  | .copy i => x i
  | .nand i j => !(x i && x j)
  | .mux i j k => if x i then x j else x k
  | .query B => busValue a b B x (w+1) le_rfl

def nextGate : Update w → Net w 1
  | .num t => .constant (fun _ => t)
  | .copy i => col i
  | .nand i j => gate2 (col i) (col j)
  | .mux i j k => switchBit (col i) (col j) (col k)
  | .query B => busGate B (w+1) le_rfl

theorem update_exact (a b : Oracle) (x : Word w) (u : Update w) :
    ev a b (nextGate u) x 0 = updateBit a b x u := by
  cases u with
  | num | copy => rfl
  | nand => rw [nextGate,gate2_eq]; rfl
  | mux => rw [nextGate,switch_eq]; rfl
  | query B => exact bus_exact ..

def bitCost (w : ℕ) := w+2 + (w+1)*(5*w+36)

theorem update_cost (u : Update w) : cost (nextGate u) ≤ bitCost w := by
  cases u with
  | num | copy | nand =>
    simp only [nextGate,bitCost,gate2,col,cost]
    all_goals nlinarith
  | mux =>
    rw [nextGate,switch_cost]
    simp only [bitCost,col,cost]
    nlinarith
  | query => exact bus_cost ..

structure Engine (n : ℕ) where
  width : ℕ
  ticks : ℕ
  load : Fin width → Initial n
  cells : Fin width → Update width
  output : Fin width

def tick (a b : Oracle) (p : Engine n) (x : Word p.width) :=
  fun i => updateBit a b x (p.cells i)

def execute (a b : Oracle) (p : Engine n) (x : Word n) : Bool :=
  ((tick a b p)^[p.ticks] (fun i => initValue x (p.load i))) p.output

def compileEngine (p : Engine n) : Net n 1 :=
  .serial (columns p.width (fun i => initGate (p.load i)))
    (.serial (unroll (columns p.width (fun i => nextGate (p.cells i))) p.ticks) (col p.output))

theorem engine_exact (a b : Oracle) (p : Engine n) (x : Word n) :
    ev a b (compileEngine p) x 0 = execute a b p x := by
  have init : ev a b (columns p.width (fun i => initGate (p.load i))) x =
      (fun i => initValue x (p.load i)) := by
    funext i
    rw [columns_eq]
    cases p.load i <;> rfl
  have tr : ev a b (columns p.width (fun i => nextGate (p.cells i))) = tick a b p := by
    funext y i
    rw [columns_eq]
    exact update_exact ..
  rw [compileEngine,ev,init,ev,unroll_exact,tr]
  rfl

def engineCost (n w t : ℕ) :=
  (n+1+w*(n+2+1)) + ((2*w+1+t*((w+1+w*(bitCost w+1))+1)) + (w+2) + 1) + 1

theorem engine_cost (p : Engine n) :
    cost (compileEngine p) ≤ engineCost n p.width p.ticks := by
  have hl := columns_bound (fun i => initGate (p.load i)) (n+2) (by
    intro i; change cost (initGate (p.load i)) ≤ _; cases p.load i <;> simp [initGate,col,cost,add_assoc])
  have ht := columns_bound (fun i => nextGate (p.cells i)) _ (fun i => update_cost (p.cells i))
  rw [compileEngine,cost,cost,unroll_cost,col,cost,engineCost]
  have := Nat.mul_le_mul_left p.ticks (Nat.add_le_add_right ht 1)
  omega

theorem engine_poly {f g h : ℕ → ℕ} (hf : Poly f) (hg : Poly g) (hh : Poly h) :
    Poly (fun i => engineCost (f i) (g i) (h i)) := by
  simp only [engineCost,bitCost]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

end
end Om
