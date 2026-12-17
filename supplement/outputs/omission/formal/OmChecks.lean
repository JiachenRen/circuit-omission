import OmLinear
import OmLayer

/- Check each earlier group directly on the same input. The validator
   contains one copy of the verifier regardless of the trail length. -/
namespace Om
open ListSearch Finset SatGrid
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 1450
set_option linter.unusedSectionVars false
variable {r d j : ℕ} {G : Type} [Field G] [Fintype G] [Module (ZMod 2) G]

def hitNet (r d : ℕ) (u : Finset (Cell G)) : Net r 1 :=
  invBit (everyNet (fun c => invBit (cellNet r d c)) u.toList)

theorem inv_eq (a b : Oracle) (x : Word r) (C : Net r 1) :
    ev a b (invBit C) x 0 = !(ev a b C x 0) := by simp [invBit,ev]

theorem hit_eq (a b : Oracle) (x : Word r) (u : Finset (Cell G)) (h : Fintype.card G ≤ 2^d) :
    ev a b (hitNet r d u) x 0 = true ↔ (graph G x ∩ u).Nonempty := by
  rw [hitNet,inv_eq,Bool.not_eq_true',← Bool.not_eq_true,every_eq]
  simp only [inv_eq,Finset.mem_toList,Bool.not_eq_true',← Bool.not_eq_true,
    cell_eq a b x _ h,Finset.Nonempty,mem_inter]
  push_neg
  simp [and_comm]

def optional (r : ℕ) : Option (Fin r) → Net r 1
  | none => .constant (fun _ => true)
  | some i => col i

theorem optional_eq (a b : Oracle) (x : Word r) (o : Option (Fin r)) :
    ev a b (optional r o) x 0 = true ↔ ∀ t, o = some t → x t = true := by
  cases o <;> simp [optional,col,ev]

def checkNet (ord : Fin j ≃ Labels G r) (d : ℕ) (p : Net r 1) (t : Trail G) (i : Fin j) :=
  andNet (andNet p (everyNet (hitNet r d) t))
    (andNet (cellNet r d (ord i).1) (optional r (ord i).2))

theorem check_eq (a b : Oracle) (x : Word r) (ord : Fin j ≃ Labels G r)
    (h : Fintype.card G ≤ 2^d) (p : Net r 1) (φ : Word r → Bool)
    (hp : ∀ y, ev a b p y 0 = φ y) (t : Trail G) (i : Fin j) :
    ev a b (checkNet ord d p t i) x 0 = true ↔ batch ord (remaining φ t) i x := by
  simp only [checkNet,andNet_eq,every_eq,hit_eq a b x _ h,cell_eq a b x _ h,optional_eq,
    hp,batch,history_criterion,Finset.Nonempty,mem_inter]

theorem inv_cost (C : Net r 1) : cost (invBit C) = cost C + 10 := by
  simp [invBit,cost]

def cellCost (r d : ℕ) := testCost d r (linCost r d)
def hitCost (r d : ℕ) := r+2 + r^2*(cellCost r d+10+16) + 10
def checkCost (r d q V : ℕ) :=
  V + (r+2 + q*(hitCost r d+16)) + cellCost r d + (r+2) + 48

theorem cell_cost (r d : ℕ) (c : Cell G) : cost (cellNet r d c) ≤ cellCost r d :=
  word_cost _ _ _ (lin_cost _)

theorem hit_cost (r d : ℕ) (u : Finset (Cell G)) (hu : u.card ≤ r^2) :
    cost (hitNet r d u) ≤ hitCost r d := by
  rw [hitNet,inv_cost,hitCost]
  have h := every_cost (fun c : Cell G => invBit (cellNet r d c)) (cellCost r d+10)
    (fun c => by rw [inv_cost]; exact Nat.add_le_add_right (cell_cost _ _ _) _) u.toList
  rw [length_toList] at h
  exact Nat.add_le_add_right (h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)) _

theorem every_inside {I : Type} (P : I → Net r 1) (M : ℕ) (l : List I)
    (hp : ∀ i ∈ l, cost (P i) ≤ M) :
    cost (everyNet P l) ≤ r+2 + l.length*(M+16) := by
  induction l with
  | nil => simp [everyNet,cost,add_assoc]
  | cons i l ih =>
    rw [everyNet,andNet_cost,List.length_cons,Nat.succ_mul]
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp hp
    have := ih k
    omega

theorem check_cost (ord : Fin j ≃ Labels G r) (d : ℕ) (p : Net r 1) (t : Trail G) (i : Fin j)
    (fit : Fits r (Fintype.card G) t) {V : ℕ} (hp : cost p ≤ V) :
    cost (checkNet ord d p t i) ≤ checkCost r d (Fintype.card G) V := by
  have ht := every_inside (hitNet r d) (hitCost r d) t
    (fun u hu => hit_cost r d u (fit.2 u hu))
  have hq := Nat.mul_le_mul_right (hitCost r d+16) (fit.1.trans (Nat.div_le_self _ _))
  have he : cost (optional r (ord i).2) = r+2 := by
    cases (ord i).2 <;> simp [optional,cost,col,add_assoc]
  have hc := cell_cost r d (ord i).1
  simp only [checkNet,andNet_cost,checkCost]
  omega

end
end Om
