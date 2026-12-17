import OmAllowance

/- One allowance per level. The width, ticks and occupied parameters
   are bounded together. A full smaller search is paid at each question.
   Silent operations are still priced at the declared local tariff. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 580000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
noncomputable section
variable {R : Type} [Fintype R] {a : Oracle} {D A : ℕ}

def childLimit (l D A i : ℕ) :=
  scheduleWork l 1 * levelRate A (scheduleWork l 1) (callPay l D A) i

def room (l D A i : ℕ) := margin D A (childLimit l D A i)

theorem limit_poly {L K : ℕ → ℕ} (D i : ℕ) (hl : ∀ j, 2^512 ≤ L j)
    (hn : Poly (fun j => 2^L j)) (hk : Poly K) :
    Poly (fun j => childLimit (L j) D (K j) i) := by
  have h := schedule_poly (fun j => enough (hl j)) hn (Poly.const 1)
  exact Poly.times h (rate_poly (fun j => callPay (L j) D (K j)) hk h
    (fun _ hz => payment_poly D hl hn hk hz) i)

theorem room_poly {L K : ℕ → ℕ} (D i : ℕ) (hl : ∀ j, 2^512 ≤ L j)
    (hn : Poly (fun j => 2^L j)) (hk : Poly K) :
    Poly (fun j => room (L j) D (K j) i) :=
  margin_poly D hk (limit_poly D i hl hn hk)

def Within (M : Layer (resize l) R a t) (q : Engine (e + guess l)) (W : ℕ) :=
  e ≤ W ∧ q.width ≤ W ∧ q.ticks ≤ W ∧
  capacity M (clockCost l W W) ∧ serviceLength M ≤ subCap l W

theorem Within.enough {M : Layer (resize l) R a t} {p : Engine (e + guess l)}
    {W : ℕ} (h : Within M p W) :
    capacity M (clockCost l p.width p.ticks) :=
  capacity_le h.2.2.2.1 (clock_up h.2.1 h.2.2.1)

theorem layers_fit (M : Layer (resize l) R a t) (p : Engine (e + guess l))
    (W : ℕ) (he : e ≤ W) (hw : p.width ≤ W) (ht : p.ticks ≤ W)
    (hm : M.M = checkBudget (resize l) (clockCost l W W))
    (ha : M.A = hashBudget (resize l)) (hm' : M.m ≤ portAllowance (rawBudget (resize l) (clockCost l W W)) W) : Within M p W := by
  refine ⟨he,hw,ht,⟨hm.ge,ha.ge⟩,?_⟩
  rw [serviceLength,hm,ha]
  exact expand_up le_rfl hm'

def innerBill (M : Layer (resize l) R a t) (q : Engine (e + guess l))
    (hl : 2^512 ≤ l) (x : Word e) (r : R) (D W : ℕ) :=
  W + bill (brute _) (exhaustive _) (scriptedBody M q hl x r) *
    stepPay D W (serviceLength M)

theorem inner_paid (M : Layer (resize l) R a t) (q : Engine (e + guess l))
    (hl : 2^512 ≤ l) (x : Word e) (r : R) (D A z : ℕ)
    (h : Within M q (margin D A z)) :
    innerBill M q hl x r D (margin D A z) ≤ callPay l D A z := by
  unfold innerBill callPay
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul
  · exact (exhaust_bound ..).trans (schedule_bound ..)
  · have hu := h.2.2.2.2
    unfold stepPay margin writerClock
    gcongr <;> exact hu

variable (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)
  (hl : 2^512 ≤ l) (v : Fin 8 → R)

def Metered (Lo : List R → Layer (resize l) R a t) (hl : 2^512 ≤ l)
    (v : Fin 8 → R) (D A : ℕ) :
    {d : ℕ} → {X : Type} → Short (guess l) d X → X → ℕ → Prop
  | _,_,.ret x,y,s => y = x ∧ s = A
  | _,_,.seq p q,y,s => ∃ x m n, Metered Lo hl v D A p x m ∧
      Metered Lo hl v D A (q x) y n ∧ s = m+n+A
  | _,_,@Short.tab _ _ I _ _ p,y,s =>
      ∃ c : I → ℕ, (∀ i, Metered Lo hl v D A (p i) (y i) (c i)) ∧ s = A+∑ i, c i
  | _,_,.up p,y,s => Metered Lo hl v D A p y s
  | d+1,_,.question p,y,s =>
      ∃ h : d < 7,
        let i := (⟨d,h⟩ : Fin 7).succ
        let M := Lo (priorCoins v i)
        ∃ (e : ℕ) (m : Engine (e + guess l)) (x : Word e)
          (u : Word (guess l) ≃ Word (guess l)) (c : Word (guess l) → ℕ),
          Within M m (room l D A d) ∧
          (∀ w, Metered Lo hl v D A (p (u w)) (execute a M.prev m (Fin.append x w)) (c w)) ∧
          y = scriptedTest M m hl x (v i) ∧
          s = A + innerBill M m hl x (v i) D (room l D A d)

theorem billed {d : ℕ} {X : Type} (q : Short (guess l) d X) (y : X) (s : ℕ)
    (hy : Metered Lo hl v D A q y s) :
    Charged A (uniformFee A (scheduleWork l 1) (callPay l D A)) q y s := by
  induction q generalizing s with
  | ret x => rw [Metered] at hy; rw [Charged]; exact ⟨hy.1.symm,hy.2.le⟩
  | seq p q ih jh =>
    rw [Metered] at hy
    obtain ⟨x,m,n,hx,he,hs⟩ := hy
    rw [Charged]
    exact ⟨x,m,n,ih _ _ hx,jh x _ _ he,hs.le⟩
  | tab p ih =>
    rw [Metered] at hy
    obtain ⟨c,hc,hs⟩ := hy
    rw [Charged]
    exact ⟨c,fun i => ih i _ _ (hc i),hs.le⟩
  | up p ih =>
    rw [Metered] at hy
    rw [Charged]
    exact ih _ _ hy
  | @question d p ih =>
    rw [Metered] at hy
    obtain ⟨h,e,m,x,u,c,hc,hw,_,hs⟩ := hy
    let i := (⟨d,h⟩ : Fin 7).succ
    let M := Lo (priorCoins v i)
    rw [Charged]
    refine ⟨fun w => execute a M.prev m (Fin.append x (u.symm w)),
      fun w => c (u.symm w),?_,?_⟩
    · intro w
      have hh := ih _ _ _ (hw (u.symm w))
      rw [u.apply_symm_apply] at hh
      exact hh
    · exact hs.le.trans (Nat.add_le_add_left
        (inner_paid M m hl x (v i) D A (childLimit l D A d) hc) _)

theorem metered_exact (hg : allGood Top Lo v) {d : ℕ} {X : Type}
    (q : Short (guess l) d X) (y : X) (s : ℕ)
    (hy : Metered Lo hl v D A q y s) : y = interp (brute _) q := by
  induction q generalizing s with
  | ret x => rw [Metered] at hy; rw [interp]; exact hy.1
  | seq p q ih jh =>
    rw [Metered] at hy
    obtain ⟨x,m,n,hx,he,_⟩ := hy
    rw [interp,← ih x m hx]
    exact jh x y n he
  | tab p ih =>
    rw [Metered] at hy
    obtain ⟨c,hc,_⟩ := hy
    rw [interp]
    exact funext fun i => ih i _ _ (hc i)
  | up p ih => rw [Metered] at hy; rw [interp]; exact ih _ _ hy
  | @question d p ih =>
    rw [Metered] at hy
    obtain ⟨h,e,m,x,u,c,hc,hw,rfl,_⟩ := hy
    let i := (⟨d,h⟩ : Fin 7).succ
    let M := Lo (priorCoins v i)
    have good : ¬violates (stage M) (v i) := by
      intro bad
      exact hg ⟨i,by rw [schedule_succ]; exact bad⟩
    apply Bool.eq_iff_iff.mpr
    rw [scripted_iff M m hl x _ good hc.enough,interp,brute_exact _ (d+1) d (by omega)]
    have out (w) := ih (u w) _ _ (hw w)
    exact ⟨fun ⟨w,h⟩ => ⟨u w,(out w).symm.trans h⟩,fun ⟨w,h⟩ => by
      refine ⟨u.symm w,(out _).trans ?_⟩
      rwa [u.apply_symm_apply]⟩



/-- On a syntactically bounded body there is headroom for all of its
    parameter and guess inputs under the same clock. -/
theorem child_time {d u : ℕ} {X : Type} (q : Short (guess l) d X)
    (hq : Sized 1 q u) (hu : u ≤ scheduleWork l 1) (y : X) (s : ℕ)
    (hy : Metered Lo hl v D A q y s) : s ≤ childLimit l D A d := by
  have h := billed Lo hl v q y s hy
  have cap := charge_bound hq (commonTariff _ _ _) hu _ _ h
  exact cap.trans (Nat.mul_le_mul_right _ hu)

end
end Om
