import OmShelf

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section
variable {R : Type} [Fintype R] {a : Oracle}
variable {S : Setting n l R a t} {d : ℕ}

/- Only the deterministic bit implementation of the two local interfaces
   and the supplied omission service are parameters. The first interface
   consults at most one strictly earlier run, the second has NO access to
   the responses except its explicit row of input bits. -/
def innerRaw (l W : ℕ) := rawBudget (resize l) (clockCost l W W)
def innerMacro (l W : ℕ) := portAllowance (innerRaw l W) W
def stageLimit (S : Setting n l R a t) (d : ℕ) := room l S.D S.A d

structure Inputs (H : Shelf S d) (v : Fin (d+1) → R) where
  costCap : ℕ
  budget : rackSize n l + laneCount l + costCap + 3 ≤ stageLimit S d
  gates : GateKit a (fetchCell S.α (enough S.hl) (censusAt S (v 0)) (earlier S H.bank v))
    (foldCells S.α (enough S.hl) d (original S)) costCap
  answer : StreamB → R → Bits (width (wires (resize l)))
  solver : Service a (wires (resize l)) (subCap l (stageLimit S d)) t answer

variable (H : Shelf S d)
def loadStage (v : Fin (d+1) → R) (u : Inputs H v) : Layer (resize l) R a t where
  prev := connect S H.bank v
  macros := expandPort u.gates
  M := checkBudget (resize l) (clockCost l (stageLimit S d) (stageLimit S d))
  A := hashBudget (resize l)
  m := innerMacro l (stageLimit S d)
  ok := total_ports u.gates (innerRaw l (stageLimit S d)) (stageLimit S d)
    ((Nat.le_add_right _ 3).trans u.budget)
  answer := u.answer
  amp := u.solver

theorem load_fits (v : Fin (d+1) → R) (u : Inputs H v) :
    Within (loadStage H v u) (verifierCPU n l) (room l S.D S.A d) := by
  have h := u.budget
  unfold stageLimit rackSize at h
  exact layers_fit _ _ _ (by omega)
    (show envSize n l + guess l + laneCount l + 3 ≤ _ by omega)
    (show 2 ≤ _ by omega) rfl rfl le_rfl

abbrev Next (H : Shelf S d) := (v : Fin (d+1) → R) → Inputs H v

def asWindow (p : List R) (h : p.length = d+1) : Fin (d+1) → R :=
  fun i => p.reverse[i.val]'(by rw [List.length_reverse,h]; exact i.isLt)

theorem as_window (v : Fin (d+1) → R) (h : (window v).length = d+1) :
    asWindow (window v) h = v := by
  funext i
  simp only [asWindow,window,List.reverse_reverse,List.getElem_ofFn]

def pushBank (u : Next H) (p : List R) : Layer (resize l) R a t :=
  if h : p.length = d+1 then loadStage H _ (u (asWindow p h)) else H.bank p

theorem push_new (u : Next H) (v : Fin (d+1) → R) :
    pushBank H u (window v) = loadStage H v (u v) := by
  rw [pushBank,dif_pos (window_size v)]
  exact congrArg (fun z => loadStage H z (u z)) (as_window v _)

theorem push_old (u : Next H) {j : ℕ} (hj : j < d) (v : Fin (j+1) → R) :
    pushBank H u (window v) = H.bank (window v) := by
  rw [pushBank,dif_neg (by rw [window_size]; omega)]

theorem push_earlier (u : Next H) {i : ℕ} (hi : i ≤ d) (v : Fin (i+1) → R) :
    earlier S (pushBank H u) v = earlier S H.bank v := by
  funext j hj x q
  dsimp only [earlier]
  rw [push_old H u (hj.trans_le hi)]

theorem keep_link (u : Next H) {i : ℕ} (hi : i ≤ d) (v : Fin (i+1) → R) :
    connect S (pushBank H u) v = connect S H.bank v := by
  rw [connect,push_earlier H u hi]; rfl

def addStage (u : Next H) : Shelf S (d+1) where
  bank := pushBank H u
  fits := by
    intro i hi v
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · rw [push_old H u h]; exact H.fits i h v
    · rw [push_new]; exact load_fits H v _
  wired := by
    intro i hi v
    rw [keep_link H u (Nat.le_of_lt_succ hi)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · rw [push_old H u h]; exact H.wired i h v
    · rw [push_new]; rfl

/- This value is used only outside the live range of the bank. -/
def emptyShelf (S : Setting n l R a t) (unused : Layer (resize l) R a t) : Shelf S 0 where
  bank := fun _ => unused
  fits i h := by omega
  wired i h := by omega

end
end Om
