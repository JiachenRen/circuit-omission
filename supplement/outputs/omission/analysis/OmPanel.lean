import OmTickets

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- A single parallel list of earlier reads, followed by a local reduction.
   In a sheet use both branches of the weight test. The reduction discards
   the unused answer. A missing input rank rejects even at a negated test. -/
variable {d : ℕ}
abbrev Row (l : ℕ) := Socket l → Bool
inductive PanelPort (l : ℕ) (d : ℕ)
  | zero
  | bit (p : Patch l) (A : InputMask l) (i : Fin (width (wires l)))
  | old {j : ℕ} (lt : j < d) (q : Ticket l j)

def usePort (e : Responses l) (r : Answers l) : PanelPort l d → Bool
  | .zero => false
  | .bit p A i => finTwoEquiv (e p.h.val p.c.val p.U A i)
  | .old _ q => r q

structure Alphabet (l : ℕ) where
  field : Large l ≃ Fin (Fintype.card (Large l))
  order : ∀ U : Finset (Large l), Blk U ≃ Fin (Fintype.card (Blk U))

def pointCode (α : Alphabet l) (p : Patch l) :=
  pairRank (α.order p.U) α.field (2^(16*l)) (block l)
def bookCode (α : Alphabet l) :=
  indexRank (arity l) (block l) (Fintype.card (Large l)/3/(2^(16*l))) α.field

inductive Panel (l : ℕ) : ℕ → Type
  | stop {d : ℕ} : Panel l d
  | mask (p : Patch l) (A : InputMask l) : Panel l 0
  | point (p : Patch l) (k : Degree l) (f : Aff k.val (space l))
      (y : Bits k.val) (x : ScalePoint p.U) : Panel l 1
  | bin (p : Patch l) (k : Degree l) (f : Draws k) (y : Bits k.val) : Panel l 2
  | tuple (p : Patch l) (k : Degree l) (f : Draws k) : Panel l 3
  | sheet (h : Past l) (why : Purpose l) (i : ScaleIndex l) : Panel l 4
  | hole (p : Focus l) (k : Degree l) (f : Draws k) (y : Bits k.val) : Panel l 5
  | group (p : Focus l) (k : Degree l) (f : Draws k) : Panel l 6

def orStop {X : Type} (q : Option X) (g : X → Panel l d) : Panel l d :=
  match q with
  | none => .stop
  | some x => g x

def unfoldTicket (α : Alphabet l) (w : Word (guess l)) : {i : ℕ} → Ticket l i → Panel l i
  | _,.denied p => orStop (guessRank (matrixRank (width (wires l)) (space l)) w) (.mask p)
  | _,.weight p k f y => orStop (guessRank (pointCode α p) w) (.point p k f y)
  | _,.lost p k f => orStop (guessRank (bitRank k.val) w) (.bin p k f)
  | _,.tests p k => orStop (guessRank (tupleRank k.val (space l)) w) (.tuple p k)
  | _,.inspect h r => orStop (guessRank (bookCode α) w) (.sheet h r)
  | _,.gap p k f => orStop (guessRank (bitRank k.val) w) (.hole p k f)
  | _,.family p k => orStop (guessRank (tupleRank k.val (space l)) w) (.group p k)

def outlet : {i : ℕ} → Panel l i → Socket l → PanelPort l i
  | _,.mask p A, .inl j => .bit p A j
  | _,.point p _ _ _ x, .inr (.inl _) => .old (by decide) (.denied {p with v := x.1})
  | _,.bin p k f y, .inr (.inr (.inl i)) =>
    if h : i.val < 2*(k.val+1) then .old (by decide) (.weight p k (f ⟨i,h⟩) y) else .zero
  | _,.tuple p k f, .inr (.inl _) => .old (by decide) (.lost p k f)
  | _,.sheet h _ i, .inr (.inr (.inr (u,y,none))) => .old (by decide) (.denied (held h i u y))
  | _,.sheet h _ i, .inr (.inr (.inr (u,y,some k))) => .old (by decide) (.tests (held h i u y) k)
  | _,.hole p k f y, .inr (.inr (.inl i)) =>
    if h : i.val < 2*(k.val+1) then .old (by decide)
      (.inspect p.h (.hit p.spent p.u k (f ⟨i,h⟩) y)) else .zero
  | _,.group p k f, .inr (.inl _) => .old (by decide) (.gap p k f)
  | _,_,_ => .zero

def finishPanel (φ : Ver l) (z : Row l) : {i : ℕ} → Panel l i → Bool
  | _,.stop => false
  | _,.mask p A => !decide (A.mulVec (packed (space l) p.v) ≠
      fun i => (finTwoEquiv.symm (z (.inl i)) : ZMod 2))
  | _,.point p k f y x => weightResult p k f y x (!single z)
  | _,.bin _ k _ _ => tooFew k z
  | _,.tuple _ _ _ => !single z
  | _,.sheet h r i => inspectResult φ h i (sheetFrom i (scoreFrom z)) r
  | _,.hole _ k _ _ => tooFew k z
  | _,.group _ _ _ => !single z

def panelValue (φ : Ver l) (e : Responses l) (r : Answers l) (p : Panel l d) :=
  finishPanel φ (fun i => usePort e r (outlet p i)) p

def bodyValue (α : Alphabet l) (φ : Ver l) (e : Responses l) (r : Answers l)
    (q : Ticket l d) (w : Word (guess l)) :=
  panelValue φ e r (unfoldTicket α w q)

def reported (r : Answers l) (h : Past l) (i : ScaleIndex l) : Sheet l :=
  sheetFrom i fun u y =>
    let p := held h i u y
    if !(r (.denied p)) then (numerator (space l) (fun k => r (.tests p k)) : ℝ)/2 else 0

theorem same_sheet (φ : Ver l) (e : Responses l) (r : Answers l)
    (h : Past l) (why : Purpose l) (i : ScaleIndex l) :
    panelValue φ e r (.sheet h why i) = inspectResult φ h i (reported r h i) why := by
  rfl

theorem same_mask (φ : Ver l) (e : Responses l) (r : Answers l)
    (p : Patch l) (A : InputMask l) :
    panelValue φ e r (.mask p A) =
      !decide (A.mulVec (packed (space l) p.v) ≠ e p.h.val p.c.val p.U A) := by
  have u : (fun i => (finTwoEquiv.symm (finTwoEquiv (e p.h.val p.c.val p.U A i)) : ZMod 2))
      = e p.h.val p.c.val p.U A := by funext i; exact finTwoEquiv.symm_apply_apply _
  change (!decide (A.mulVec (packed (space l) p.v) ≠
    fun i => (finTwoEquiv.symm (finTwoEquiv (e p.h.val p.c.val p.U A i)) : ZMod 2))) = _
  rw [u]

end
end Om
