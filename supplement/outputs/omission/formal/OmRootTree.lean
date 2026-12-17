import OmRootStep

/- Depth-limited coefficient search. The node count charges false prefixes,
   repeated roots, and last coefficients which fail the final equality. -/
namespace Om
open Polynomial Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def letters (p : Bi F) := univ.filter (fun a => (front p).eval a = 0)

theorem letters_eq (p : Bi F) (h : front p ≠ 0) :
    letters p = (front p).roots.toFinset := by
  ext a
  simp [letters,mem_roots h,IsRoot.def]

theorem child_sum (p : Bi F) (h : front p ≠ 0) :
    (∑ a ∈ letters p, (front (descend p a)).natDegree) ≤ (front p).natDegree := by
  refine (sum_le_sum (fun a _ => (child_width p h a).2)).trans ?_
  rw [letters_eq p h]
  simp only [← count_roots]
  rw [Multiset.toFinset_sum_count_eq]
  exact card_roots' _

def nodes (p : Bi F) : ℕ → ℕ
  | 0 => 1
  | k+1 => ∑ a ∈ letters p, nodes (descend p a) k

theorem layer_bound (p : Bi F) (h : front p ≠ 0) (k : ℕ) :
    nodes p (k+1) ≤ (front p).natDegree := by
  induction k generalizing p with
  | zero =>
    simp only [nodes,sum_const,smul_eq_mul,mul_one,letters_eq p h]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  | succ k ih =>
    rw [nodes]
    exact (sum_le_sum fun a _ => ih _ (child_width p h a).1).trans (child_sum p h)

def fitsCoeffs (k : ℕ) (q : F[X]) := ∀ i, k ≤ i → q.coeff i = 0

theorem shift_coeffs (a : F) (q : F[X]) (k : ℕ) :
    fitsCoeffs (k+1) (C a + X*q) ↔ fitsCoeffs k q := by
  constructor
  · intro h i hi
    simpa [coeff_add,coeff_X_mul] using h (i+1) (Nat.succ_le_succ hi)
  · intro h i hi
    cases i with
    | zero => omega
    | succ i => simp [coeff_add,coeff_X_mul,h i (by omega)]

def rr (p : Bi F) : ℕ → Finset F[X]
  | 0 => if p.eval 0 = 0 then {0} else ∅
  | k+1 => (letters p).biUnion fun a => (rr (descend p a) k).image (fun q => C a + X*q)

theorem mem_rr (p : Bi F) (k : ℕ) (q : F[X]) :
    q ∈ rr p k ↔ p.IsRoot q ∧ fitsCoeffs k q := by
  induction k generalizing p q with
  | zero =>
    have hf : fitsCoeffs 0 q ↔ q = 0 := by
      constructor
      · intro h
        ext i
        exact (h i (Nat.zero_le i)).trans (coeff_zero i).symm
      · rintro rfl; simp [fitsCoeffs]
    rw [hf,rr]
    by_cases hz : q = 0
    · subst q; split <;> simp_all [IsRoot.def]
    · split <;> simp [hz]
  | succ k ih =>
    rw [rr,mem_biUnion]
    constructor
    · rintro ⟨a,_,ha⟩
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      rw [ih,descend_root] at hv
      exact ⟨hv.1,(shift_coeffs ..).mpr hv.2⟩
    · rintro ⟨hr,hf⟩
      have he : C (q.coeff 0) + X*q.divX = q := by rw [add_comm,X_mul_divX_add]
      have h0 := front_has_root p q hr
      rw [← coeff_zero_eq_eval_zero] at h0
      refine ⟨q.coeff 0,mem_filter.mpr ⟨mem_univ _,h0⟩,mem_image.mpr ⟨q.divX,?_,he⟩⟩
      rw [ih,descend_root,he,← shift_coeffs (q.coeff 0),he]
      exact ⟨hr,hf⟩

theorem rr_exact (p : Bi F) (s : ℕ) (q : F[X]) :
    q ∈ rr (cleanX p) (s+1) ↔ p.IsRoot q ∧ q.natDegree ≤ s := by
  rw [mem_rr,cleanX_root,natDegree_le_iff_coeff_eq_zero]
  rfl


/-- The path predicate includes all tested prefixes. The child bound does
    not require successful completion to a polynomial root. -/
inductive PathRR (p : Bi F) : ℕ → Bi F → Prop
  | start : PathRR p 0 (cleanX p)
  | next {i v a} : PathRR p i v → a ∈ letters v → PathRR p (i+1) (descend v a)

theorem path_box {p v : Bi F} {x y k : ℕ} (hp : box p x y) (h : PathRR p k v) :
    box v (x+k*y) y := by
  induction h with
  | start => simpa using clean_box hp
  | next _ _ ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact descend_box ih _

theorem root_charge {p : Bi F} (hp : p ≠ 0) (s : ℕ) :
    let v := cleanX p
    let q := Fintype.card F
    (∑ i ∈ range (s+1), nodes v i * q) + nodes v (s+1) ≤
        (1+s*p.natDegree)*q + p.natDegree := by
  intro v q
  have h := leading_nonzero p hp
  have hL (i : ℕ) : nodes v (i+1) ≤ p.natDegree :=
    (layer_bound _ h i).trans ((natDegree_map_le ..).trans (mapY_deg ..))
  apply Nat.add_le_add _ (hL s)
  rw [← sum_mul]
  apply Nat.mul_le_mul_right
  rw [sum_range_succ',nodes,add_comm]
  apply Nat.add_le_add_left
  simpa using sum_le_card_nsmul (range s) (fun i => nodes v (i+1)) p.natDegree
    (fun i _ => hL i)

end
end Om
