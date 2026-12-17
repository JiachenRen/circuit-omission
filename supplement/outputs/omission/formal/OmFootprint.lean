import OmCompiler
import OmWorlds

/- Circuit traces use the intermediate value in the baseline computation.
   Changing the oracle elsewhere cannot redirect a later address. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1250000
abbrev Point := Σ n, Word n
abbrev Tape := Point → Bool

def runBase (a : Tape) {n k} (C : Net n k) : Word n → Word k :=
  ev (fun l x => a ⟨l,x⟩) (fun _ _ => false) C

def touches (a : Tape) {n k} : Net n k → Word n → Finset Point
  | .base l, x => {⟨l,x⟩}
  | .pair f g, x => touches a f x ∪ touches a g x
  | .serial f g, x => touches a f x ∪ touches a g (runBase a f x)
  | .wires _, _ => ∅
  | .constant _, _ => ∅
  | .nand, _ => ∅
  | .ask _, _ => ∅

theorem trace_bound (a : Tape) {n k} (C : Net n k) (x : Word n) :
    (touches a C x).card ≤ cost C ∧ ∀ p ∈ touches a C x, p.1 ≤ cost C := by
  induction C with
  | pair f g ih jh =>
    rw [touches,cost]
    have hu := card_union_le (touches a f x) (touches a g x)
    refine ⟨by have := (ih x).1; have := (jh x).1; omega,?_⟩
    intro p hp
    rcases mem_union.mp hp with h|h
    · have := (ih x).2 p h; omega
    · have := (jh x).2 p h; omega
  | serial f g ih jh =>
    rw [touches,cost]
    have hu := card_union_le (touches a f x) (touches a g (runBase a f x))
    specialize jh (runBase a f x)
    refine ⟨by have := (ih x).1; omega,?_⟩
    intro p hp
    rcases mem_union.mp hp with h|h
    · have := (ih x).2 p h; omega
    · have := jh.2 p h; omega
  | _ => simp [cost,touches]

theorem trace_same (a a' : Tape) {n k} (C : Net n k) (x : Word n)
    (h : ∀ p ∈ touches a C x, a' p = a p) : runBase a' C x = runBase a C x := by
  induction C with
  | base l =>
    have he := h ⟨l,x⟩ (by simp [touches])
    simp [runBase,ev,he]
  | pair f g ih jh =>
    rw [touches] at h
    have hf := ih x (fun p hp => h p (mem_union_left _ hp))
    have hg := jh x (fun p hp => h p (mem_union_right _ hp))
    change Fin.append (runBase a' f x) (runBase a' g x) = Fin.append (runBase a f x) (runBase a g x)
    rw [hf,hg]
  | serial f g ih jh =>
    rw [touches] at h
    have hf := ih x (fun p hp => h p (mem_union_left _ hp))
    have hg := jh (runBase a f x) (fun p hp => h p (mem_union_right _ hp))
    change runBase a' g (runBase a' f x) = runBase a g (runBase a f x)
    rw [hf,hg]
  | _ => rfl

structure Description where
  r : ℕ
  net : Net r (width r)
  plain : baseOnly net

def sizeD (c : Description) := cost c.net

def valueD (a : Tape) (c : Description) (x : Word c.r) : Bits (width c.r) :=
  fun i => if runBase a c.net x i then 1 else 0

theorem stable_value (a a' : Tape) (c : Description)
    (h : ∀ p : Point, p.1 ≤ sizeD c → a' p = a p) : valueD a' c = valueD a c := by
  funext x
  have he := trace_same a a' c.net x (fun p hp => h p ((trace_bound a c.net x).2 p hp))
  funext i
  unfold valueD
  rw [he]

def spike (a : Tape) {n} (u : Word n) (p : Point) : Bool := if p = ⟨n,u⟩ then true else a p

def hitsAt (a : Tape) (n : ℕ) (c : Description) (x : Word c.r) :=
  univ.filter (fun u : Word n => (⟨n,u⟩ : Point) ∈ touches a c.net x)

theorem hits_bound (a : Tape) (n : ℕ) (c : Description) (x : Word c.r) :
    (hitsAt a n c x).card ≤ sizeD c := by
  apply le_trans _ (trace_bound a c.net x).1
  apply card_le_card_of_injOn (fun u => (⟨n,u⟩ : Point))
  · exact fun _ h => (mem_filter.mp h).2
  · intro i _ j _ h
    simpa using h

theorem hits_same (a : Tape) {n} (u : Word n) (c : Description) (x : Word c.r)
    (h : u ∉ hitsAt a n c x) : valueD (spike a u) c x = valueD a c x := by
  have he := trace_same a (spike a u) c.net x (fun p hp => by
    rw [spike,if_neg]
    intro e
    exact h (mem_filter.mpr ⟨mem_univ _,e ▸ hp⟩))
  funext i
  unfold valueD
  rw [he]

end
end Om
