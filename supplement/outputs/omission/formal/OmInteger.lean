import OmRealGates

/- An exact simulation by integer paths. Divide the squared accepting
   weight by the squared total weight, with just one final rounding. -/
namespace Om
open Finset Complex
section
set_option maxHeartbeats 1850000
set_option maxRecDepth 1550
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I]

abbrev Instruction (I : Type) := BitPort I Address × RealGate I

noncomputable def toRound (r : Instruction I) : RoundQ I Address :=
  ⟨r.1,actionQ r.2,mass_preserved r.2,gap_preserved r.2⟩

def pathVector (x : I → ℤ) (f : Address → Bool) : List (Instruction I) → I → ℤ
  | [] => x
  | r :: rs => integerStep r.2 (fun i =>
      pathVector x f rs (if f (r.1.addr i) then r.1.flip i else i))

theorem path_rep (x : I → ℤ) (f : Address → Bool) (rs : List (Instruction I)) :
    ∃ c, qrun (scaleVec 1 x) f (rs.map toRound) = scaleVec c (pathVector x f rs) := by
  induction rs with
  | nil => exact ⟨1,rfl⟩
  | cons r rs ih =>
    obtain ⟨c,he⟩ := ih
    rw [List.map_cons,qrun,he]
    exact step_rep r.2 (fun i => pathVector x f rs (wire r.1 f i)) c

def weightZ (s : Finset I) (x : I → ℤ) := ∑ i ∈ s, (x i).natAbs ^ 2

theorem weight_eq (s : Finset I) (x : I → ℤ) (c : ℂ) :
    prob s (scaleVec c x) = normSq c * (weightZ s x : ℝ) := by
  simp only [prob,weightZ,Nat.cast_sum,mul_sum,scaleVec,map_mul,normSq_intCast]
  apply sum_congr rfl
  intro i _
  apply congrArg (normSq c * ·)
  rw [← sq]
  rw [Nat.cast_pow]
  rw [← Int.cast_natCast, Int.natCast_natAbs,Int.cast_abs, _root_.sq_abs]

def scaledVote (s : Finset I) (x : I → ℤ) := (96*weightZ s x) / weightZ univ x

theorem ratio_bound (c : ℝ) (u v : ℕ) (h : c * (v : ℝ) = 1) :
    |((96*u/v : ℕ) : ℝ) - 96 * (c*(u : ℝ))| ≤ 1 := by
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro e; simp [e] at h)
  have lower : ((96*u/v : ℕ) : ℝ) * v ≤ 96 * (u : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (96*u) v
  have upper : 96 * (u : ℝ) < (v : ℝ) * (((96*u/v : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ (96*u) hv
  have eq : 96 * (c * (u : ℝ)) * v = 96 * (u : ℝ) := by
    calc
      _ = 96 * u * (c*v) := by ring
      _ = _ := by rw [h,mul_one]
  rw [abs_le]
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  constructor <;> apply le_of_mul_le_mul_right _ hv' <;> linarith

theorem meter_bound (s : Finset I) (x : I → ℤ) (f : Address → Bool) (rs : List (Instruction I))
    (hx : mass (scaleVec 1 x) = 1) :
    |(scaledVote s (pathVector x f rs) : ℝ) - 96 * prob s (qrun (scaleVec 1 x) f (rs.map toRound))| ≤ 1 := by
  obtain ⟨c,he⟩ := path_rep x f rs
  have h := qrun_mass _ hx f (rs.map toRound)
  change prob univ _ = _ at h
  rw [he,weight_eq] at h ⊢
  exact ratio_bound _ _ _ h

end
end Om
