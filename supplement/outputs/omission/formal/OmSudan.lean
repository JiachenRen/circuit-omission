import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval
import OmEliminate
import OmRootTree
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/- Reed–Solomon list recovery by bivariate interpolation (Sudan). -/
namespace Om
open Polynomial Finset
open scoped Classical

set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Exponent pairs `(a, b)` of `X^a Y^b` with weighted degree `a + s b ≤ D`. -/
def monos (s D : ℕ) : Finset (ℕ × ℕ) :=
  (range (D + 1) ×ˢ range (D + 1)).filter fun ab => ab.1 + s * ab.2 ≤ D

/-- Evaluate `Q ∈ F[X][Y]` at `X = u`, `Y = y`. -/
noncomputable def beval (Q : Polynomial (Polynomial F)) (u y : F) : F :=
  (Q.map (evalRingHom u)).eval y

/-- Number of listed pairs on the graph of `p`. -/
noncomputable def agree (P : Finset (F × F)) (p : F[X]) : ℕ :=
  (P.filter fun e => p.eval e.1 = e.2).card

theorem monos_card (s D : ℕ) (hs : 1 ≤ s) : (D + 1) * (D / s + 1) ≤ 2 * (monos s D).card := by
  let R := range (D+1) ×ˢ range (D/s+1)
  have sub : monos s D ⊆ R := by
    intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    refine mem_product.mpr ⟨(mem_product.mp h).1, mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    rw [Nat.le_div_iff_mul_le hs,mul_comm]
    omega
  have rev : (R \ monos s D).card ≤ (monos s D).card := by
    let f := fun z : ℕ × ℕ => (D-z.1,D/s-z.2)
    have bounds {z} (hz : z ∈ R \ monos s D) : z.1 ≤ D ∧ z.2 ≤ D/s := by
      simpa [R,Nat.lt_succ_iff] using (mem_sdiff.mp hz).1
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hx,hy⟩ := bounds hz
      have hd := Nat.div_le_self D s
      have ht : D < z.1+s*z.2 := by
        by_contra! hu
        exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨by simp; omega,hu⟩)
      apply mem_filter.mpr
      dsimp only [f]
      refine ⟨by simp; omega,?_⟩
      rw [Nat.mul_sub_left_distrib]
      have hv := Nat.mul_div_le D s
      omega
    · intro a ha b hb h
      obtain ⟨aa,ab⟩ := bounds ha
      obtain ⟨ba,bb⟩ := bounds hb
      simp only [f,Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
  have hh := card_sdiff_add_card_eq_card sub
  simp only [R,card_product,card_range] at hh rev
  omega

abbrev Axis (s D : ℕ) := {i // i ∈ monos s D}

noncomputable def assemble (s D : ℕ) (w : Axis s D → F) : Bi F :=
  ∑ i : Axis s D, monomial i.val.2 (monomial i.val.1 (w i))

noncomputable def rowAt (s D : ℕ) (e : F × F) (w : Axis s D → F) : F :=
  ∑ i : Axis s D, w i * e.1^i.val.1 * e.2^i.val.2

theorem eval_row (s D : ℕ) (e : F × F) (w : Axis s D → F) :
    beval (assemble s D w) e.1 e.2 = rowAt s D e w := by
  simp [beval,assemble,rowAt,Polynomial.map_sum,eval_finset_sum,map_monomial,
    eval_monomial]

theorem rowAt_lin (s D : ℕ) : linRows (rowAt (F := F) s D) := by
  intro j u v a
  simp only [rowAt,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,sum_sub_distrib,
    mul_sum,mul_assoc]

noncomputable def interpolate (P : Finset (F × F)) (s D : ℕ) : Bi F :=
  assemble s D (kernelVec (rowAt s D) P.toList (univ : Finset (Axis s D)).toList)

theorem interpolation (P : Finset (F × F)) (s D : ℕ) (hs : 1 ≤ s)
    (hdim : P.card < (monos s D).card) :
    let Q := interpolate P s D
    Q ≠ 0 ∧ box Q D (D / s) ∧ (∀ e ∈ P, beval Q e.1 e.2 = 0) ∧
      ∀ p : F[X], p.natDegree ≤ s → D < agree P p → Q.IsRoot p := by
  let A := Axis s D
  let Q := assemble (F := F) s D
  have coeff (w : A → F) (i : A) : ((Q w).coeff i.val.2).coeff i.val.1 = w i := by
    simp only [Q,assemble,finset_sum_coeff]
    rw [sum_eq_single i]
    · simp [coeff_monomial]
    · intro j _ hj
      rw [coeff_monomial]
      split
      · rename_i h
        rw [coeff_monomial, if_neg (fun t => hj (Subtype.ext (Prod.ext t h)))]
      · simp
    · exact fun hn => (hn (mem_univ _)).elim
  have outer (w : A → F) : (Q w).natDegree ≤ D/s := by
    dsimp only [Q,assemble]
    apply natDegree_sum_le_of_forall_le
    intro i _
    have h := (mem_filter.mp i.property).2
    apply (natDegree_monomial_le _).trans
    rw [Nat.le_div_iff_mul_le hs,mul_comm]
    omega
  have substdeg (w : A → F) (p : F[X]) (hp : p.natDegree ≤ s) :
      ((Q w).eval p).natDegree ≤ D := by
    dsimp [Q,assemble]
    rw [eval_finset_sum]
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [eval_monomial]
    refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_monomial_le _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp))).trans ?_)
    rw [mul_comm _ s]
    exact (mem_filter.mp i.property).2
  let cols := (univ : Finset (Axis s D)).toList
  let w := kernelVec (rowAt s D) P.toList cols
  have hw : w ≠ 0 ∧ ∀ e ∈ P.toList, rowAt s D e w = 0 :=
    kernel_ok (rowAt s D) (rowAt_lin s D) P.toList cols (by simpa [cols,Axis] using hdim) (nodup_toList _)
  have zero (e : F × F) (h : e ∈ P) : beval (Q w) e.1 e.2 = 0 :=
    (eval_row s D e w).trans (hw.2 e (mem_toList.mpr h))
  refine ⟨?_,⟨outer w,?_⟩,zero,?_⟩
  · intro h
    apply hw.1
    funext i
    change Q w = 0 at h
    rw [← coeff w i,h,coeff_zero,coeff_zero,Pi.zero_apply]
  · intro j
    change ((assemble s D w).coeff j).natDegree ≤ D
    rw [assemble,finset_sum_coeff]
    apply natDegree_sum_le_of_forall_le
    intro i _
    rw [coeff_monomial]
    split
    · exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ
        (mem_range.mp (mem_product.mp (mem_filter.mp i.property).1).1))
    · simp
  · intro p hp ha
    change (Q w).IsRoot p
    rw [IsRoot.def]
    let T := P.filter fun e => p.eval e.1 = e.2
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun e : {u // u ∈ T} => e.val.1)
    · intro a b hab
      have ha' := (mem_filter.mp a.property).2
      have hb' := (mem_filter.mp b.property).2
      exact Subtype.ext (Prod.ext hab (ha'.symm.trans ((congrArg p.eval hab).trans hb')))
    · intro e
      have h := zero e.val (mem_filter.mp e.property).1
      rw [← (mem_filter.mp e.property).2] at h
      change (evalRingHom e.val.1) _ = 0
      rw [← eval₂_at_apply,← eval_map]
      exact h
    · rw [Fintype.card_coe]
      exact (substdeg w p hp).trans_lt ha

theorem sudan (P : Finset (F × F)) (s D : ℕ) (hs : 1 ≤ s) (hdim : P.card < (monos s D).card) :
    ∃ Q : Polynomial (Polynomial F), Q ≠ 0 ∧ Q.natDegree ≤ D / s ∧
      (∀ e ∈ P, beval Q e.1 e.2 = 0) ∧
      ∀ p : F[X], p.natDegree ≤ s → D < agree P p → Q.IsRoot p := by
  have h := interpolation P s D hs hdim
  exact ⟨_,h.1,h.2.1.1,h.2.2⟩

theorem interpolation_charge (P : Finset (F × F)) (s D : ℕ) (hs : 1 ≤ s)
    (hdim : P.card < (monos s D).card) :
    let v := cleanX (interpolate P s D)
    let q := Fintype.card F
    (∑ i ∈ range (s+1), nodes v i * q) + nodes v (s+1) ≤
      (1+s*(D/s))*q + D/s := by
  have h := interpolation P s D hs hdim
  have d := h.2.1.1
  exact (root_charge h.1 s).trans (Nat.add_le_add (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left s d) _)) d)

/-- All polynomials of degree at most `s` agreeing with more than `D` pairs. -/
noncomputable def candidates (P : Finset (F × F)) (s D : ℕ) : Finset F[X] :=
  if 1 ≤ s ∧ P.card < (monos s D).card then
    (rr (cleanX (interpolate P s D)) (s+1)).filter
      fun p => p.natDegree ≤ s ∧ D < agree P p
  else ∅

theorem mem_candidates (P : Finset (F × F)) (s D : ℕ) (hs : 1 ≤ s)
    (hdim : P.card < (monos s D).card) (p : F[X]) (hp : p.natDegree ≤ s) (ha : D < agree P p) :
    p ∈ candidates P s D := by
  rw [candidates,if_pos ⟨hs,hdim⟩]
  have h := interpolation P s D hs hdim
  exact mem_filter.mpr ⟨(rr_exact ..).mpr ⟨h.2.2.2 p hp ha,hp⟩,hp,ha⟩

theorem candidates_card (P : Finset (F × F)) (s D : ℕ) : (candidates P s D).card ≤ D / s := by
  rw [candidates]
  split
  · rename_i h
    have hi := interpolation P s D h.1 h.2
    have sub : rr (cleanX (interpolate P s D)) (s+1) ⊆ (interpolate P s D).roots.toFinset := by
      intro v hv
      exact Multiset.mem_toFinset.mpr ((mem_roots hi.1).mpr ((rr_exact ..).mp hv).1)
    exact (card_filter_le _ _).trans ((card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans hi.2.1.1)))
  · simp

end Om
