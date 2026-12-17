import OmDriver

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- Rectangular storage. Only polynomial-length arrays may use a bit
   per position. Quantified words are stored in binary, not by address
   masks or tables indexed by the possible words. -/
variable {X Y : Type} {b : ℕ}
structure Layout (X : Type) (b : ℕ) where
  put : X → Word b
  get : Word b → X
  back : ∀ x, get (put x) = x

def firstW (x : Word (b+n)) : Word b := fun i => x (Fin.castAdd _ i)
def lastW (x : Word (b+n)) : Word n := fun i => x (Fin.natAdd b i)

theorem leftW (x : Word b) (y : Word n) : firstW (Fin.append x y) = x :=
  funext (Fin.append_left _ _)
theorem rightW (x : Word b) (y : Word n) : lastW (Fin.append x y) = y :=
  funext (Fin.append_right _ _)

def Layout.pair (A : Layout X b) (B : Layout Y n) : Layout (X × Y) (b+n) where
  put x := Fin.append (A.put x.1) (B.put x.2)
  get z := (A.get (firstW z), B.get (lastW z))
  back x := by dsimp only; rw [leftW,rightW,A.back,B.back]

def literalLayout (b : ℕ) : Layout (Word b) b := ⟨id,id,fun _ => rfl⟩

def Layout.byRank (u : X ≃ Fin n) (h : n ≤ 2^b) (x₀ : X) : Layout X b where
  put x := (rankWord b).symm (Fin.castLE h (u x))
  get w := (guessRank u w).getD x₀
  back x := by dsimp only; rw [rank_lengths]; rfl

def addressLayout (n : ℕ) : Layout (Fin (n+1)) (n+1) :=
  Layout.byRank (Equiv.refl _) (below_power _) 0

def Layout.vector (A : Layout X b) (n : ℕ) : Layout (Fin n → X) (n*b) where
  put f i := let u := finProdFinEquiv.symm i; A.put (f u.1) u.2
  get z i := A.get fun j => z (finProdFinEquiv (i,j))
  back x := by
    funext i
    simp only [Equiv.symm_apply_apply,A.back]

def maskLayout [Fintype X] [DecidableEq X] (u : X ≃ Fin n) : Layout (Finset X) n where
  put S i := decide (u.symm i ∈ S)
  get w := univ.filter fun x => w (u x) = true
  back S := by ext x; simp

abbrev Boundary (n : ℕ) := Fin (n+1) × Word n
def boundaryCode (n : ℕ) : Layout (Boundary n) (n+1+n) :=
  (addressLayout n).pair (literalLayout n)

def boardOrder (l : ℕ) := Fintype.equivFin (Board l)
def boardCode (l : ℕ) := maskLayout (boardOrder l)
def pastBits (l : ℕ) := Fintype.card (Small l)+1 +
  Fintype.card (Small l)*Fintype.card (Board l)

def pastStorage (l : ℕ) :=
  (addressLayout (Fintype.card (Small l))).pair
    ((boardCode l).vector (Fintype.card (Small l)))

def pastData (p : Past l) : Fin (Fintype.card (Small l)+1) ×
    (Fin (Fintype.card (Small l)) → Folder l) :=
  (⟨p.val.length,Nat.lt_succ_of_le (p.property.1.trans (Nat.div_le_self ..))⟩,
    fun i => if h : i.val < p.val.length then p.val[i.val] else ∅)

def readPast (z : Fin (Fintype.card (Small l)+1) ×
    (Fin (Fintype.card (Small l)) → Folder l)) : Past l :=
  let t := List.ofFn (fun i : Fin z.1.val => z.2 (Fin.castLE (Nat.le_of_lt_succ z.1.isLt) i))
  if h : Fits (2^l) (Fintype.card (Small l)) t then ⟨t,h⟩ else ⟨[],by simp [Fits]⟩

theorem past_back (p : Past l) : readPast (pastData p) = p := by
  have he : List.ofFn (fun i : Fin (pastData p).1.val =>
      (pastData p).2 (Fin.castLE (Nat.le_of_lt_succ (pastData p).1.isLt) i)) = p.val := by
    refine Eq.trans ?_ (List.ofFn_getElem p.val)
    apply congrArg List.ofFn
    funext i
    dsimp only [pastData,Fin.castLE]
    rw [dif_pos (show i.val < p.val.length from i.isLt)]
  unfold readPast
  dsimp only
  rw [he,dif_pos p.property]

def pastLayout (l : ℕ) : Layout (Past l) (pastBits l) where
  put p := (pastStorage l).put (pastData p)
  get z := readPast ((pastStorage l).get z)
  back p := by dsimp only; rw [Layout.back,past_back]

def laneCount (l : ℕ) := Fintype.card (Socket l)
def laneNumber (l : ℕ) : Socket l ≃ Fin (laneCount l) := Fintype.equivFin _

end
end Om
