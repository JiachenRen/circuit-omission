import OmBranch

/- The outer compiler is allowed nonlinear overhead in the cost of a
   child. That overhead is incurred once per question, not once per
   continuation. Arbitrary, even mutually inconsistent, replies can
   select different execution paths at different occurrences. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
noncomputable section
variable {b B d α U u v : ℕ} {X : Type} {fee : ℕ → ℕ → ℕ}

/-- α caps the deterministic work at a node. The abstract fee caps all
    work particular to a question, given a common child time bound.
    Child executions certify the clock of the body to be compiled. -/
def Charged (α : ℕ) (fee : ℕ → ℕ → ℕ) :
    {d : ℕ} → {X : Type} → Short b d X → X → ℕ → Prop
  | _,_,.ret x,y,t => x = y ∧ t ≤ α
  | _,_,.seq p q,y,t => ∃ x u v, Charged α fee p x u ∧ Charged α fee (q x) y v ∧ t ≤ u+v+α
  | _,_,@Short.tab _ _ I _ _ p,y,t =>
      ∃ c : I → ℕ, (∀ i, Charged α fee (p i) (y i) (c i)) ∧ t ≤ α+∑ i, c i
  | _,_,.up p,y,t => Charged α fee p y t
  | d+1,_,.question p,_,t =>
      ∃ (f : Word b → Bool) (c : Word b → ℕ),
        (∀ w, Charged α fee (p w) (f w) (c w)) ∧ t ≤ α+fee d (univ.sup c)

structure Tariff (α B U : ℕ) (fee : ℕ → ℕ → ℕ) where
  pos : 0 < B
  rate : ℕ → ℕ
  basic : ∀ i, α ≤ rate i
  up : ∀ i, rate i ≤ rate (i+1)
  question : ∀ i z m, 0 < m → m ≤ U → z ≤ m * rate i → fee i z ≤ B * (m * rate (i+1))

theorem Sized.pos {q : Short b d X} (s : Sized B q u) : 0 < u := by
  induction s <;> omega

theorem charge_bound {q : Short b d X} (s : Sized B q u) (T : Tariff α B U fee)
    (hu : u ≤ U) (x : X) (t : ℕ) (h : Charged α fee q x t) : t ≤ u * T.rate d := by
  induction s generalizing t with
  | @done d X y =>
    rw [Charged] at h
    rw [one_mul]
    exact h.2.trans (T.basic _)
  | @seq d X Y p q u' v' _ _ ih jh =>
    rw [Charged] at h
    obtain ⟨a,m,n,hm,hn,ht⟩ := h
    rw [Nat.succ_mul,add_mul]
    exact ht.trans (Nat.add_le_add (Nat.add_le_add (ih (by omega) _ _ hm)
      (jh a (by omega) _ _ hn)) (T.basic _))
  | @tab d I Y _ p z _ ih =>
    rw [Charged] at h
    obtain ⟨c,hc,ht⟩ := h
    rw [add_mul,one_mul,mul_assoc]
    apply ht.trans
    apply Nat.add_le_add (T.basic _)
    have cap (i : I) := Nat.le_trans (Nat.le_mul_of_pos_left z
      (Fintype.card_pos_iff.mpr ⟨i⟩)) ((Nat.le_add_left _ 1).trans hu)
    exact (sum_le_sum (s := univ) (fun i _ => ih i (cap i) _ _ (hc i))).trans (by simp)
  | @up d X p z _ ih =>
    rw [Charged] at h
    exact (ih hu _ _ h).trans (Nat.mul_le_mul_left _ (T.up d))
  | @ask d p z sp ih =>
    rw [Charged] at h
    obtain ⟨f,c,hc,ht⟩ := h
    rw [add_mul,one_mul,mul_assoc]
    apply ht.trans
    apply Nat.add_le_add (T.basic _)
    have hz : z ≤ U := (Nat.le_mul_of_pos_left z T.pos).trans ((Nat.le_add_left _ _).trans hu)
    exact T.question d _ z (sp (fun _ => false)).pos hz (Finset.sup_le fun i _ => ih i hz _ _ (hc i))
  | grow _ hle ih =>
    exact (ih (hle.trans hu) _ _ h).trans (Nat.mul_le_mul_right _ hle)

def bottomTariff (α B U : ℕ) (h : 0 < B) : Tariff α B U (fun _ z => B*z) where
  pos := h
  rate := fun _ => α
  basic := fun _ => le_rfl
  up := fun _ => le_rfl
  question := fun _ _ _ _ _ hz => Nat.mul_le_mul_left B hz



def levelRate (α U : ℕ) (fee : ℕ → ℕ) : ℕ → ℕ
  | 0 => α
  | d+1 =>
    let r := levelRate α U fee d
    r + fee (U*r)

def higherTariff (α U : ℕ) (fee : ℕ → ℕ) (hf : Monotone fee) :
    Tariff α 1 U (fun _ => fee) where
  pos := Nat.one_pos
  rate := levelRate α U fee
  basic := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (Nat.le_add_right ..)
  up := fun _ => Nat.le_add_right ..
  question := by
    intro i z m hm hU hz
    rw [one_mul]
    exact (hf (hz.trans (Nat.mul_le_mul_right _ hU))).trans
      ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hm))

theorem bottom_time (l : ℕ) (φ : Ver (resize l)) (e : Responses (resize l))
    (y : Bool) (h : Charged α (fun _ z => 2^guess (resize l)*z)
      (program (resize l) φ e) y t) : t ≤ innerWork l * α :=
  charge_bound (all_branches ..) (bottomTariff _ _ _ (by positivity)) le_rfl y t h

def fullTime (l α : ℕ) (fee : ℕ → ℕ) :=
  scheduleWork l 1 * levelRate α (scheduleWork l 1) fee 7

theorem outer_time {fee : ℕ → ℕ} (l : ℕ) (φ : Ver l) (e : Responses l)
    (y : Bool) (hf : Monotone fee) (h : Charged α (fun _ => fee) (program l φ e) y t) :
    t ≤ fullTime l α fee :=
  charge_bound (all_branches ..) (higherTariff _ _ _ hf) le_rfl y t h

theorem rate_poly {A S : ℕ → ℕ} (F : ℕ → ℕ → ℕ) (ha : Poly A) (hs : Poly S)
    (hf : ∀ z, Poly z → Poly (fun i => F i (z i))) (d : ℕ) :
    Poly (fun i => levelRate (A i) (S i) (F i) d) := by
  induction d with
  | zero => exact ha
  | succ d ih => exact Poly.plus ih (hf _ (Poly.times hs ih))

theorem inner_poly {L : ℕ → ℕ} (hl : ∀ i, 2^512 ≤ L i) (hn : Poly (fun i => 2^L i)) :
    Poly (fun i => innerWork (L i)) :=
  schedule_poly (l := fun i => resize (L i)) (fun i => inner_scale _ (hl i))
    (resize_poly (fun i => enough (hl i)) hn) (Poly.bound (fun i =>
      Nat.pow_le_pow_right (by decide : 0 < 2) (shrink_twice (L i) (hl i))) hn)

theorem full_poly {L A : ℕ → ℕ} (F : ℕ → ℕ → ℕ)
    (hl : ∀ i, 512 ≤ L i) (hn : Poly (fun i => 2^L i)) (ha : Poly A)
    (hf : ∀ z, Poly z → Poly (fun i => F i (z i))) :
    Poly (fun i => fullTime (L i) (A i) (F i)) := by
  have hs := schedule_poly hl hn (Poly.const 1)
  exact Poly.times hs (rate_poly F ha hs hf 7)


/-- One shared upper clock per stage, chosen before any transcripts. -/
def uniformFee (α U : ℕ) (f : ℕ → ℕ) (d _ : ℕ) :=
  f (U*levelRate α U f d)

def commonTariff (α U : ℕ) (f : ℕ → ℕ) :
    Tariff α 1 U (uniformFee α U f) where
  pos := Nat.one_pos
  rate := levelRate α U f
  basic := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact ih.trans (Nat.le_add_right ..)
  up := fun _ => Nat.le_add_right ..
  question := by
    intro i z m hm _ _
    rw [one_mul,uniformFee,levelRate]
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hm)

theorem common_time (l : ℕ) (φ : Ver l) (e : Responses l)
    (y : Bool) {f : ℕ → ℕ}
    (h : Charged α (uniformFee α (scheduleWork l 1) f) (program l φ e) y t) :
    t ≤ fullTime l α f :=
  charge_bound (all_branches ..) (commonTariff _ _ _) le_rfl y t h

end
end Om
