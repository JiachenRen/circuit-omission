import OmChecks
import OmComposed

/- Given a one-output verifier circuit, build the parts for the padded
   query. Include the attempted witness prefix on the same input. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 1600
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {n r l t : ℕ} {R : Type} [Fintype R] {a : Oracle}

def instanceNet (l : ℕ) (p : Net (2^l) 1) : Parts l where
  checks := checkNet (ordering l) (5*l+6) p
  hashes := hashNet (arity l)

def capacity (P : Layer l R a t) (V : ℕ) :=
  checkCost (2^l) (5*l+6) (2^(5*l+6)) V ≤ P.M ∧
  linCost (arity l) (width (wires l)) ≤ P.A

theorem build_ok (P : Layer l R a t) (hl : 512 ≤ l) (V : ℕ) (hV : capacity P V)
    (φ : Ver l) (p : Net (2^l) 1) (hp : cost p ≤ V) (hs : ∀ x, ev a P.prev p x 0 = φ x) :
    realizes P φ (instanceNet l p) := by
  constructor
  · intro h fit i
    refine ⟨(check_cost _ _ p h i fit hp).trans ?_,fun x => ?_⟩
    · rw [small_size]
      exact hV.1
    · exact check_eq _ _ x (ordering l) (small_size _).le p φ hs h i
  · intro U hu A
    refine ⟨(lin_cost _).trans hV.2,hash_exact a P.prev _ U A ?_⟩
    rw [large_size l hl,hu]
    exact (numeric_budget l hl).2.2.2.2.2.1

def demand (hn : n ≤ r) (k : ℕ) (x : Word n) (i : Fin n) : Net r 1 :=
  if i.val < k then matchBit (col (Fin.castLE hn i)) (bitZ (x i))
  else .constant (fun _ => true)

def trialNet (hn : n ≤ r) (C : Net n 1) (k : ℕ) (x : Word n) : Net r 1 :=
  andNet (.serial (.wires (Fin.castLE hn)) C)
    (everyNet (demand hn k x) (List.finRange n))

theorem bitZ_injective : Function.Injective bitZ := by
  intro x y
  cases x <;> cases y <;> decide

theorem demand_eq (a b : Oracle) (hn : n ≤ r) (k : ℕ) (x : Word n) (z : Word r) (i : Fin n) :
    ev a b (demand hn k x i) z 0 = true ↔ i.val < k → x i = z (Fin.castLE hn i) := by
  rw [demand]
  split
  · rename_i hi
    rw [matchBit_eq,bitZ_injective.eq_iff]
    simp [col,ev,hi,eq_comm]
  · rename_i hi
    simp [ev,hi]

theorem trial_net (a b : Oracle) (hn : n ≤ 2^l) (C : Net n 1)
    (k : ℕ) (x : Word n) (z : Word (2^l)) :
    ev a b (trialNet hn C k x) z 0 = trial hn (fun y => ev a b C y 0) k x z := by
  apply Bool.eq_iff_iff.mpr
  rw [trialNet,andNet_eq,every_eq]
  simp only [List.mem_finRange,forall_true_left,demand_eq,trial,agrees,Bool.and_eq_true,
    decide_eq_true_eq,ev]
  rfl

def prefixCost (r n v : ℕ) := (r+n+1+v+1)+(r+2+n*(r+12+16))+16

theorem prefix_cost (hn : n ≤ r) (C : Net n 1) (k : ℕ) (x : Word n) :
    cost (trialNet hn C k x) ≤ prefixCost r n (cost C) := by
  have h (i : Fin n) : cost (demand hn k x i) ≤ r+12 := by
    rw [demand]
    split
    · rw [matchBit]
      split <;> simp [inv_cost,col,cost]
    · rw [cost]; omega
  have ht := every_cost _ _ h (List.finRange n)
  rw [List.length_finRange] at ht
  rw [trialNet,andNet_cost,cost,cost,prefixCost]
  omega


theorem stays_mono {b j X} (S : Dispatch b) {D E : DomainS b}
    (h : ∀ i p, D i p → E i p) (w : Short b j X) (hw : stays S D w) : stays S E w := by
  induction w with
  | ret => rw [stays]; trivial
  | seq p q ih jh =>
    rw [stays] at hw ⊢
    exact ⟨ih hw.1,jh _ hw.2⟩
  | tab p ih =>
    rw [stays] at hw ⊢
    exact fun i => ih i (hw i)
  | up p ih =>
    rw [stays] at hw ⊢
    exact ih hw
  | question p ih =>
    rw [stays] at hw ⊢
    exact ⟨fun i => ih i (hw.1 i),h _ _ hw.2⟩

abbrev SubVerifier (l : ℕ) (R : Type) :=
  Fin 7 → Ver (resize l) → List R → Net (2^resize l) 1

variable (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)

def restrictions (hn : n ≤ 2^l) (C : Net n 1) (k : ℕ) (x : Word n) : Parts l :=
  instanceNet l (trialNet hn C k x)

def subParts (S : SubVerifier l R) : Variants l R :=
  fun i p h => instanceNet _ (S i p h)

def shortNet (S : SubVerifier l R) (v : Fin 8 → R) (i : Fin 7) (p : Ver (resize l)) :=
  let h := priorCoins v i.succ
  capacity (Lo h) (cost (S i p h)) ∧ ∀ x, ev a (Lo h).prev (S i p h) x 0 = p x

def reaches (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1) (S : SubVerifier l R)
    (v : Fin 8 → R) (k : ℕ) (x : Word n) :=
  stays (brute _) (onlyInvoked l (shortNet Lo S v))
    (program l (trial hn (fun y => ev a Top.prev C y 0) k x)
      (compiledAnswers Top (enough hl) (restrictions hn C k x) (v 0)))

def runNet (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1) (S : ℕ → Word n → SubVerifier l R) :=
  compiledScan Top Lo hl hn (fun y => ev a Top.prev C y 0) (restrictions hn C)
    (fun k x => subParts (S k x))

theorem net_scan_error [DecidableEq R] (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1)
    (S : ℕ → Word n → SubVerifier l R)
    (ho : capacity Top (prefixCost (2^l) n (cost C)))
    (hs : ∀ v k, k ≤ n → ∀ x, reaches Top Lo hl hn C (S k x) v k x) :
    2^t * (univ.filter fun v : Fin 8 → R =>
      ¬ (ev a Top.prev C (runNet Top Lo hl hn C S v) 0 = true ↔ ∃ y, ev a Top.prev C y 0 = true)).card ≤
      Fintype.card R ^ 8 := by
  refine compiled_scan_error Top Lo hl hn (fun y => ev a Top.prev C y 0)
    (restrictions hn C) (fun k x => subParts (S k x)) ?_ ?_
  · intro k _ x
    exact build_ok Top (enough hl) _ ho _ _ (prefix_cost hn C k x)
      (trial_net a Top.prev hn C k x)
  · intro v k hk x
    refine stays_mono _ ?_ _ (hs v k hk x)
    intro i p hp hi
    obtain ⟨hcap,hp'⟩ := hp hi
    exact build_ok _ (inner_scale l hl) _ hcap _ _ le_rfl hp'


end
end Om
