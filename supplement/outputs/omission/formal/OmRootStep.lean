import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision


/- Lemma 7. One coefficient step of Roth–Ruckenstein, including common
   powers of X. Inseparable factors are handled by Taylor coefficients. -/
namespace Om
open Polynomial Finset
noncomputable section
variable {F : Type} [Field F] [DecidableEq F]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000

abbrev Bi (F : Type) [Field F] := Polynomial (Polynomial F)

def mapY (p : Bi F) (f : ℕ → F[X] → F[X]) : Bi F :=
  ∑ j ∈ p.support, monomial j (f j (p.coeff j))

theorem coeff_mapY (p : Bi F) (f : ℕ → F[X] → F[X]) (hz : ∀ i, f i 0 = 0) (j : ℕ) :
    (mapY p f).coeff j = f j (p.coeff j) := by
  rw [mapY, finset_sum_coeff, sum_eq_single j]
  · rw [coeff_monomial, if_pos rfl]
  · intro i _ hi
    rw [coeff_monomial, if_neg hi]
  · intro h
    have he : p.coeff j = 0 := by simpa [mem_support_iff] using h
    simp [he,hz]

def firstX (p : Bi F) : ℕ :=
  if h : p.support.Nonempty then p.support.inf' h (fun j => (p.coeff j).natTrailingDegree) else 0

def cleanX (p : Bi F) := mapY p fun _ r => r /ₘ X^firstX p

def front (p : Bi F) := p.map (evalRingHom 0)

theorem coeff_front (p : Bi F) (j : ℕ) : (front p).coeff j = (p.coeff j).coeff 0 := by
  rw [front,coeff_map,coeff_zero_eq_eval_zero]
  rfl

theorem firstX_le (p : Bi F) (j i : ℕ) (h : (p.coeff j).coeff i ≠ 0) : firstX p ≤ i := by
  have hmem := mem_support_iff.mpr (show p.coeff j ≠ 0 from fun e => h (by simp [e]))
  rw [firstX,dif_pos ⟨_,hmem⟩]
  exact (inf'_le _ hmem).trans (natTrailingDegree_le_of_ne_zero h)

theorem cleanX_coeff (p : Bi F) (j : ℕ) :
    (cleanX p).coeff j = p.coeff j /ₘ X^firstX p := by
  rw [cleanX,coeff_mapY _ _ (fun _ => by simp)]

theorem restoreX (p : Bi F) (j : ℕ) :
    (cleanX p).coeff j * X^firstX p = p.coeff j := by
  have hd : X^firstX p ∣ p.coeff j := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_contra h
    exact hi.not_le (firstX_le p j i h)
  rw [cleanX_coeff,mul_comm]
  have hm := modByMonic_add_div (p.coeff j) (monic_X_pow (firstX p))
  rwa [(modByMonic_eq_zero_iff_dvd (monic_X_pow _)).mpr hd,zero_add] at hm

theorem restored (p : Bi F) : C (X^firstX p) * cleanX p = p := by
  ext j
  rw [coeff_C_mul,mul_comm,restoreX]

theorem cleanX_root (p : Bi F) (q : F[X]) : (cleanX p).IsRoot q ↔ p.IsRoot q := by
  have h := congrArg (eval q) (restored p)
  rw [eval_mul,eval_C] at h
  rw [IsRoot.def,IsRoot.def,← h,mul_eq_zero,or_iff_right (pow_ne_zero _ X_ne_zero)]

theorem leading_nonzero (p : Bi F) (hp : p ≠ 0) : front (cleanX p) ≠ 0 := by
  have hh : p.support.Nonempty := by
    by_contra h
    exact hp (support_eq_empty.mp (not_nonempty_iff_eq_empty.mp h))
  obtain ⟨j,hj,hfirst⟩ := exists_mem_eq_inf' hh (fun j => (p.coeff j).natTrailingDegree)
  have hv : firstX p = (p.coeff j).natTrailingDegree := by rw [firstX,dif_pos hh,hfirst]
  have h := coeff_mul_X_pow ((cleanX p).coeff j) (firstX p) 0
  rw [restoreX,zero_add] at h
  intro e
  have eq := congrArg (fun v : F[X] => v.coeff j) e
  dsimp only at eq
  rw [coeff_front,← h,hv,coeff_zero] at eq
  exact (coeff_natTrailingDegree_ne_zero.mpr (mem_support_iff.mp hj)) eq

def scaleY (p : Bi F) := mapY p fun j q => q * X^j

def descend (p : Bi F) (a : F) := cleanX (scaleY (p.comp (X + C (C a))))

theorem scaleY_eval (p : Bi F) (v : F[X]) : (scaleY p).eval v = p.eval (X*v) := by
  conv => rhs; arg 2; rw [p.as_sum_support]
  simp only [scaleY,mapY,eval_finset_sum,eval_monomial,mul_pow,mul_assoc]

theorem descend_root (p : Bi F) (a : F) (v : F[X]) :
    (descend p a).IsRoot v ↔ p.IsRoot (C a + X*v) := by
  rw [descend,cleanX_root,IsRoot.def,IsRoot.def,scaleY_eval,eval_comp,eval_add,eval_X,eval_C,add_comm]


theorem scaleY_coeff (p : Bi F) (j : ℕ) : (scaleY p).coeff j = p.coeff j * X^j := by
  rw [scaleY,coeff_mapY _ _ (fun _ => by simp)]

theorem initial_slice (p : Bi F) (j : ℕ) :
    (front (cleanX p)).coeff j = (p.coeff j).coeff (firstX p) := by
  rw [coeff_front]
  have h := coeff_mul_X_pow ((cleanX p).coeff j) (firstX p) 0
  rw [restoreX,zero_add] at h
  exact h.symm

theorem child_width (p : Bi F) (h : front p ≠ 0) (a : F) :
    front (descend p a) ≠ 0 ∧
    (front (descend p a)).natDegree ≤ rootMultiplicity a (front p) := by
  let v := p.comp (X + C (C a))
  let b := rootMultiplicity a (front p)
  have hv : front v = (front p).comp (X + C a) := by
    dsimp only [v,front]
    rw [map_comp,Polynomial.map_add,map_X,map_C]
    change _ = (_ : F[X]).comp (X + C a)
    simp
  have hn : front v ≠ 0 := by
    intro hz
    apply h
    have hz' := congrArg (fun t : F[X] => t.comp (X - C a)) hz
    rw [hv] at hz'
    simpa [comp_assoc,add_comp] using hz'
  have hm : ((scaleY v).coeff b).coeff b ≠ 0 := by
    have hb : b = (front v).natTrailingDegree := by
      rw [hv,← rootMultiplicity_eq_natTrailingDegree]
    rw [scaleY_coeff,coeff_mul_X_pow',if_pos le_rfl,Nat.sub_self,← coeff_front,hb]
    exact coeff_natTrailingDegree_ne_zero.mpr hn
  refine ⟨leading_nonzero _ (fun h0 => hm (by change scaleY v = 0 at h0; simp [h0])),?_⟩
  have low := firstX_le _ _ _ hm
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  change b < j at hj
  change (front (cleanX (scaleY v))).coeff j = 0
  rw [initial_slice,scaleY_coeff,coeff_mul_X_pow',if_neg (not_le_of_gt (low.trans_lt hj))]

theorem front_has_root (p : Bi F) (q : F[X]) (h : p.IsRoot q) :
    (front p).IsRoot (q.eval 0) := by
  change (Polynomial.map (evalRingHom 0) p).eval (evalRingHom 0 q) = 0
  rw [eval_map,eval₂_at_apply,IsRoot.def.mp h,map_zero]


def box (p : Bi F) (x y : ℕ) := p.natDegree ≤ y ∧ ∀ j, (p.coeff j).natDegree ≤ x

theorem mapY_deg (p : Bi F) (f : ℕ → F[X] → F[X]) : (mapY p f).natDegree ≤ p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  exact fun j hj => (natDegree_monomial_le _).trans (le_natDegree_of_ne_zero (mem_support_iff.mp hj))

theorem clean_box {p : Bi F} {x y : ℕ} (h : box p x y) : box (cleanX p) x y := by
  refine ⟨(mapY_deg ..).trans h.1,fun j => ?_⟩
  rw [cleanX_coeff,natDegree_divByMonic _ (monic_X_pow _)]
  exact (Nat.sub_le ..).trans (h.2 j)

theorem shift_box {p : Bi F} {x y : ℕ} (h : box p x y) (a : F) :
    box (p.comp (X + C (C a))) x y := by
  constructor
  · apply natDegree_comp_le.trans
    rw [natDegree_X_add_C,mul_one]
    exact h.1
  · intro j
    rw [comp_eq_sum_left,Polynomial.sum,finset_sum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro i _
    have he : (X+C (C a) : Bi F)^i = ((X+C a)^i).map C := by
      rw [Polynomial.map_pow,Polynomial.map_add,map_X,map_C]
    rw [coeff_C_mul,he,coeff_map]
    apply natDegree_mul_le.trans
    rw [natDegree_C,add_zero]
    exact h.2 i

theorem descend_box {p : Bi F} {x y : ℕ} (h : box p x y) (a : F) :
    box (descend p a) (x+y) y := by
  apply clean_box
  have hs := shift_box h a
  refine ⟨(mapY_deg ..).trans hs.1,fun j => ?_⟩
  rw [scaleY_coeff]
  by_cases hj : j ≤ y
  · apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    exact Nat.add_le_add (hs.2 j) hj
  · rw [coeff_eq_zero_of_natDegree_lt (hs.1.trans_lt (lt_of_not_ge hj))]
    simp

end
end Om
