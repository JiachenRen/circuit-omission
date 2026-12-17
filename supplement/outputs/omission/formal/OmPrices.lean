import OmBuilt

/- Polynomial description budgets for this compiler. V measures a
   single supplied circuit. The price does not include finding that
   circuit or running the solver. -/
namespace Om
set_option maxHeartbeats 2700000
set_option maxRecDepth 1800
section

def checkBudget (l V : ℕ) := checkCost (2^l) (5*l+6) (2^(5*l+6)) V
def hashBudget (l : ℕ) := linCost (arity l) (width (wires l))
def rawBudget (l V : ℕ) := descCap
  (submitBound (wires l) (arity l) (2^l) (width (wires l)) (checkBudget l V) (hashBudget l))

theorem poly_power (f : ℕ → ℕ) (hf : Poly f) (i : ℕ) : Poly (fun n => f n ^ i) := by
  induction i with
  | zero => simp only [pow_zero]; exact Poly.const _
  | succ i ih => simp only [pow_succ]; exact Poly.times ih hf

theorem below_power (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have : 0 < 2^n := by positivity
    rw [pow_succ]
    omega

theorem poly_width {w : ℕ → ℕ} (hw : Poly w) : Poly (fun n => width (w n)) := by
  have hc := Poly.bound (f := fun n => Nat.clog 2 (w n + 2)) (fun n =>
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (below_power (w n + 2)))
      (Poly.plus hw (Poly.const 2))
  apply Poly.bound _ (Poly.plus (Poly.const 2) (poly_power _ hc 2))
  exact fun n => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

theorem poly_lin {r k : ℕ → ℕ} (hr : Poly r) (hk : Poly k) :
    Poly (fun m => linCost (r m) (k m)) := by
  simp only [linCost]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

theorem poly_check {r d q v : ℕ → ℕ} (hr : Poly r) (hd : Poly d) (hq : Poly q) (hv : Poly v) :
    Poly (fun m => checkCost (r m) (d m) (q m) (v m)) := by
  have := poly_lin hr hd
  simp only [checkCost,hitCost,cellCost,testCost,sq]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

theorem poly_prefix {r n v : ℕ → ℕ} (hr : Poly r) (hn : Poly n) (hv : Poly v) :
    Poly (fun m => prefixCost (r m) (n m) (v m)) := by
  simp only [prefixCost]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

theorem poly_submit {r j n k v h : ℕ → ℕ} (hr : Poly r) (hj : Poly j) (hn : Poly n)
    (hk : Poly k) (hv : Poly v) (hh : Poly h) :
    Poly (fun m => submitBound (r m) (j m) (n m) (k m) (v m) (h m)) := by
  simp only [submitBound,acceptBound,tallyCost]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

theorem poly_raw {l V : ℕ → ℕ} (hn : Poly (fun m => 2^l m)) (hv : Poly V) :
    Poly (fun m => rawBudget (l m) (V m)) := by
  have hl := Poly.bound (fun m => below_power (l m)) hn
  have hd := Poly.plus (Poly.times (Poly.const 5) hl) (Poly.const 6)
  have hq : Poly (fun m => 2^(5*l m+6)) := by
    simp only [pow_add,mul_comm 5 (l _),pow_mul]
    exact Poly.times (poly_power _ hn 5) (Poly.const _)
  have hj := Poly.times (Poly.times hq hq) (Poly.plus hn (Poly.const 1))
  have hr : Poly (fun m => wires (l m)) := by
    simp only [wires,mul_comm 60 (l _),pow_mul]
    exact poly_power _ hn 60
  have hk := poly_width hr
  have hs := poly_submit hr hj hn hk (poly_check hn hd hq hv) (poly_lin hj hk)
  exact Poly.plus (poly_power _ hs 2) (Poly.times (Poly.const 8) hs)

end
end Om
