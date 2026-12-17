import OmPacking
import OmPorts

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- No circuit is chosen by an evaluation result. The only circuit shape
   depends on n and l. The prefix and instruction are data. -/
def rackSize (n l : ℕ) := envSize n l + guess l
def verifierCPU (n l : ℕ) : Engine (envSize n l + guess l) :=
  panelCPU (rackSize n l) (laneCount l)

variable (α : Alphabet l) (h : 512 ≤ l) {d : ℕ}

def packQuery (x : Boundary n) (q : Ticket l d) : Word (envSize n l) :=
  (envelopeCode n α).put (x,marshal α h q)

def frontEnd (d : ℕ) (w : Word (rackSize n l)) : Option (Boundary n × Panel l d) :=
  let z := (envelopeCode n α).get (firstW w)
  (unmarshal α h d z.2).map fun q => (z.1,unfoldTicket α (lastW w) q)

theorem front_back (x : Boundary n) (q : Ticket l d) (w : Word (guess l)) :
    frontEnd (n := n) α h d (Fin.append (packQuery α h x q) w) = some (x,unfoldTicket α w q) := by
  simp only [frontEnd,packQuery,leftW,rightW,Layout.back,marshal_ok,Option.map]

abbrev PriorRead (n l d : ℕ) := (j : ℕ) → j < d → Boundary n → Ticket l j → Bool

def performRead (E : Boundary n → Responses l) (T : PriorRead n l d)
    (x : Boundary n) : PanelPort l d → Bool
  | .zero => false
  | .bit p A i => finTwoEquiv (E x p.h.val p.c.val p.U A i)
  | .old lt q => T _ lt x q

def fetchCell (E : Boundary n → Responses l) (T : PriorRead n l d)
    (w : Word (rackSize n l)) (j : Fin (laneCount l)) : Bool :=
  match frontEnd (n := n) α h d w with
  | none => false
  | some (x,p) => performRead E T x (outlet p ((laneNumber l).symm j))

def foldCells (d : ℕ) (F : Boundary n → Ver l)
    (w : Word (rackSize n l)) (row : Word (laneCount l)) : Bool :=
  match frontEnd (n := n) α h d w with
  | none => false
  | some (x,p) => finishPanel (F x) (row ∘ laneNumber l) p

def interfaceAt (F : Boundary n → Ver l) (E : Boundary n → Responses l)
    (T : PriorRead n l d) : Oracle :=
  prefixPort (fetchCell α h E T) (foldCells α h d F)

theorem port_agreement (E : Boundary n → Responses l)
    (T : PriorRead n l d) (r : Answers l) (x : Boundary n)
    (agree : ∀ j hj q, T j hj x q = r q) (p : PanelPort l d) :
    performRead E T x p = usePort (E x) r p := by
  cases p with
  | zero | bit => rfl
  | old lt q => exact agree _ lt q

/-- The theorem applies to arbitrary earlier answers, without any
    assumption that the solver or a particular tape is correct. -/
theorem built_body (a : Oracle) (F : Boundary n → Ver l) (E : Boundary n → Responses l)
    (T : PriorRead n l d) (r : Answers l) (x : Boundary n)
    (agree : ∀ j hj q, T j hj x q = r q) (q : Ticket l d) (w : Word (guess l)) :
    execute a (interfaceAt α h F E T) (verifierCPU n l)
      (Fin.append (packQuery α h x q) w) = bodyValue α (F x) (E x) r q w := by
  rw [verifierCPU,interfaceAt,bodyValue]
  refine (panel_cpu_exact a (fetchCell α h E T) (foldCells α h d F) _).trans ?_
  simp only [foldCells,front_back]
  apply congrArg (fun z => finishPanel (F x) z (unfoldTicket α w q))
  funext i
  simp only [Function.comp_apply,fetchCell,front_back,Equiv.symm_apply_apply]
  exact port_agreement E T r x agree _

end
end Om
