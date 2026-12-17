import OmScripted

/- Quantitative interface for the still separate bit implementations.
   Fix one exponent D for ordinary code generation and the local work.
   A single invocation is priced from its child bound. All seven
   substitutions take place outside the polynomially long stage loops. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 270000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
noncomputable section

def margin (D A z : ℕ) := (A+z+2)^(D+1)

/- Even a constant circuit pays for its declared input width. A macro
   is required for every length through twice the raw budget. Keep that
   padding outside the allowance W for the active computation. -/
def portAllowance (B W : ℕ) := 2*B + W + 2

def subCap (l W : ℕ) :=
  let B := rawBudget (resize l) (clockCost l W W)
  expandedCap B (portAllowance B W)

def stepPay (D W V : ℕ) := margin D W V + writerClock W V

def callPay (l D A z : ℕ) :=
  let W := margin D A z
  W + innerWork l * stepPay D W (subCap l W)

def price (l D A : ℕ) := fullTime l A (callPay l D A)

theorem clock_up {w₁ w₂ t₁ t₂ : ℕ} (hw : w₁ ≤ w₂) (ht : t₁ ≤ t₂) :
    clockCost l w₁ t₁ ≤ clockCost l w₂ t₂ := by
  have h (n : ℕ) : engineCost n w₁ t₁ ≤ engineCost n w₂ t₂ := by
    unfold engineCost bitCost
    gcongr
  unfold clockCost prefixCost
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left (h _) _) _) _) _

theorem check_up {u v : ℕ} (h : u ≤ v) : checkBudget l u ≤ checkBudget l v := by
  unfold checkBudget checkCost
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right h _) _) _) _

theorem sub_up {u v r a K h x y : ℕ} (hu : u ≤ v) (hx : x ≤ y) :
    submitBound r a K h u x ≤ submitBound r a K h v y := by
  unfold submitBound acceptBound
  gcongr

theorem cap_up {u v : ℕ} (h : u ≤ v) : descCap u ≤ descCap v :=
  Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 8 h)

theorem expand_up {u v x y : ℕ} (h : u ≤ v) (k : x ≤ y) :
    expandedCap u x ≤ expandedCap v y :=
  cap_up (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) (Nat.add_le_add_right k _))

theorem subCap_mono (l : ℕ) : Monotone (subCap l) := by
  intro u v huv
  have hb : rawBudget (resize l) (clockCost l u u) ≤ rawBudget (resize l) (clockCost l v v) :=
    cap_up (sub_up (check_up (clock_up huv huv)) le_rfl)
  exact expand_up hb (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ hb) huv) _)

theorem payment_mono (l D A : ℕ) : Monotone (callPay l D A) := by
  intro u v huv
  have h : margin D A u ≤ margin D A v := by unfold margin; gcongr
  have h' := subCap_mono l h
  apply Nat.add_le_add h
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add
  · apply Nat.pow_le_pow_left
    exact Nat.add_le_add_right (Nat.add_le_add h h') _
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h' (Nat.add_le_add_right h _))

variable {L A Z W V : ℕ → ℕ}

theorem margin_poly (D : ℕ) (ha : Poly A) (hz : Poly Z) :
    Poly (fun i => margin D (A i) (Z i)) :=
  poly_power _ (Poly.plus (Poly.plus ha hz) (Poly.const 2)) _

theorem subCap_poly (hl : ∀ i, 2^512 ≤ L i) (hn : Poly (fun i => 2^L i)) (hw : Poly W) :
    Poly (fun i => subCap (L i) (W i)) := by
  have h := fun i => enough (hl i)
  have raw := poly_raw (l := fun i => resize (L i)) (resize_poly h hn)
    (poly_clock h hn hw hw)
  exact expanded_poly _ _ raw (Poly.plus (Poly.plus (Poly.times (Poly.const 2) raw) hw) (Poly.const 2))

theorem payment_poly (D : ℕ) (hl : ∀ i, 2^512 ≤ L i)
    (hn : Poly (fun i => 2^L i)) (ha : Poly A) (hz : Poly Z) :
    Poly (fun i => callPay (L i) D (A i) (Z i)) := by
  have hw := margin_poly D ha hz
  have hv := subCap_poly hl hn hw
  exact Poly.plus hw (Poly.times (inner_poly hl hn)
    (Poly.plus (margin_poly D hw hv) (poly_writer _ _ hw hv)))

theorem price_poly (D : ℕ) (hl : ∀ i, 2^512 ≤ L i)
    (hn : Poly (fun i => 2^L i)) (ha : Poly A) :
    Poly (fun i => price (L i) D (A i)) :=
  full_poly (fun i => callPay (L i) D (A i)) (fun i => enough (hl i)) hn ha
    (fun _ hz => payment_poly D hl hn ha hz)

def overall (D A n : ℕ) :=
  let l := paddedLog n
  if 2^512 ≤ l then (n+1)*(A+price l D A)
  else (n+1)*(A+A*2^(2^l))

theorem double_mono {a b : ℕ} (h : a ≤ b) : 2^(2^a) ≤ (2^(2^b) : ℕ) :=
  Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) h)

/-- The external parameter i can count input description, tape precision
    and witness length together. The witness length alone is insufficient. -/
theorem overall_poly (D : ℕ) (ha : Poly A) (hn : Poly Z) :
    Poly (fun i => overall D (A i) (Z i)) := by
  let f := fun i => max (2^512) (paddedLog (Z i))
  have hw : Poly (fun i => 2^paddedLog (Z i)) :=
    Poly.bound (fun i => (pad_range (Z i)).2)
      (Poly.times (Poly.const 2) (Poly.plus hn (Poly.const 1)))
  have h : Poly (fun i => 2^f i) := by
    apply Poly.bound _ (Poly.plus (Poly.const (2^(2^512))) hw)
    intro i
    dsimp only [f]
    rcases le_total (2^512) (paddedLog (Z i)) with h|h
    · rw [max_eq_right h]; exact Nat.le_add_left ..
    · rw [max_eq_left h]; exact Nat.le_add_right ..
  have hp := price_poly (L := f) D (fun i => le_max_left ..) h ha
  apply Poly.bound _ (Poly.times (Poly.plus hn (Poly.const 1))
    (Poly.plus ha (Poly.plus hp (Poly.times ha (Poly.const (2^(2^(2^512))))))))
  intro i
  dsimp only [overall]
  split <;> apply Nat.mul_le_mul_left
  · rename_i hl
    have eq : f i = paddedLog (Z i) := max_eq_right hl
    rw [eq]
    exact Nat.add_le_add_left (Nat.le_add_right ..) _
  · rename_i hl
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_left _ (double_mono (le_of_not_ge hl))


end
end Om
