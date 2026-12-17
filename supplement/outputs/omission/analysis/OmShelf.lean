import OmAssembly
import OmPortMacros
import OmDriverGrid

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

/- A shelf of depth d contains just the completed smaller reductions
   0,...,d-1.  Its next compiler sees exactly d+1 coins including the
   first (outer) coin.  It has no argument for the current or later ones. -/
structure Setting (n l : ℕ) (R : Type) [Fintype R] (a : Oracle) (t : ℕ) where
  α : Alphabet l
  top : Layer l R a t
  hl : 2^512 ≤ l
  hn : n ≤ 2^l
  C : Net n 1
  D : ℕ
  A : ℕ

abbrev Banks (l : ℕ) (R : Type) [Fintype R] (a : Oracle) (t : ℕ) :=
  List R → Layer (resize l) R a t

variable (S : Setting n l R a t) {d : ℕ}

def original (x : Boundary n) : Ver l :=
  trial S.hn (fun y => ev a S.top.prev S.C y 0) x.1.val x.2

def censusAt (r : R) (x : Boundary n) : Responses l :=
  compiledAnswers S.top (enough S.hl) (restrictions S.hn S.C x.1.val x.2) r

def installDriver (L : Banks l R a t) (v : Fin 8 → R) (x : Boundary n) : Driver l R a t :=
  ⟨S.α,original S x,censusAt S (v 0) x,L,S.hl,v,S.D,S.A,envSize n l,verifierCPU n l,
    fun {_} q => packQuery S.α (enough S.hl) x q⟩

def window (v : Fin (d+1) → R) := (List.ofFn v).reverse

def shrinkTape {b : ℕ} (v : Fin b → R) (d : ℕ) (h : d < b) : Fin (d+1) → R :=
  fun i => v (Fin.castLE h i)

def earlier (L : Banks l R a t) (v : Fin (d+1) → R) : PriorRead n l d :=
  fun j hj x q =>
    let sub := shrinkTape v j (by omega)
    scriptedTest (L (window sub)) (verifierCPU n l) S.hl
      (packQuery S.α (enough S.hl) x q) (v ⟨j+1,by omega⟩)

def connect (L : Banks l R a t) (v : Fin (d+1) → R) :=
  interfaceAt S.α (enough S.hl) (original S) (censusAt S (v 0)) (earlier S L v)

structure Shelf (S : Setting n l R a t) (s : ℕ) where
  bank : Banks l R a t
  fits : ∀ i, i < s → ∀ v : Fin (i+1) → R,
    Within (bank (window v)) (verifierCPU n l) (room l S.D S.A i)
  wired : ∀ i, i < s → ∀ v : Fin (i+1) → R,
    (bank (window v)).prev = connect S bank v

theorem window_size (v : Fin (d+1) → R) : (window v).length = d+1 := by
  simp [window]

theorem window_injective : Function.Injective (window (R := R) (d := d)) := by
  intro u v h
  exact List.ofFn_injective (List.reverse_injective h)

theorem short_window (i : Fin 7) (v : Fin 8 → R) :
    window (shrinkTape v i.val (by omega)) = priorCoins v i.succ := by
  unfold window priorCoins
  apply congrArg List.reverse
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    rw [List.getElem_take',List.getElem_ofFn,List.getElem_ofFn]
    rfl

theorem earlier_eval (L : Banks l R a t) (i : Fin 7) (v : Fin 8 → R)
    (x : Boundary n) (j : ℕ) (hj : j < i.val) (q : Ticket l j) :
    earlier S L (shrinkTape v i.val (by omega)) j hj x q =
      issued (installDriver S L v x) q := by
  have u : window (shrinkTape (shrinkTape v i.val (by omega)) j (by omega)) =
      priorCoins v (Fin.succ ⟨j,ticket_levels q⟩) := short_window ⟨j,ticket_levels q⟩ v
  unfold earlier
  dsimp only
  rw [u]
  rfl

theorem driver_matches (H : Shelf S 7) (v : Fin 8 → R) (x : Boundary n) :
    matchesPanel (installDriver S H.bank v x) := by
  constructor
  · intro i
    have h := H.fits i.val i.isLt (shrinkTape v i.val (by omega))
    rw [short_window] at h
    exact h
  · intro j q w
    let i : Fin 7 := ⟨j,ticket_levels q⟩
    have h := H.wired i.val i.isLt (shrinkTape v i.val (by omega))
    rw [short_window] at h
    change execute a (H.bank (priorCoins v i.succ)).prev (verifierCPU n l)
      (Fin.append (packQuery S.α (enough S.hl) x q) w) = _
    rw [h]
    exact built_body S.α (enough S.hl) a (original S) (censusAt S (v 0))
      (earlier S H.bank (shrinkTape v i.val (by omega))) (issued (installDriver S H.bank v x))
      x (earlier_eval S H.bank i v x) q w

end
end Om
