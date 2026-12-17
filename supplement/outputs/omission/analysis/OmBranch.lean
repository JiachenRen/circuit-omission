import OmBitWriter

/- A structural clock certificate. In a sequential computation the
   allowance for its continuation must hold for *every* intermediate
   value. A question pays B times a bound common to all guess words.
   B=1 measures one compiled body, B=2^b measures exhaustive search. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
noncomputable section
variable {b d B u v : ℕ} {X Y : Type}

inductive Sized (B : ℕ) : {d : ℕ} → {X : Type} → Short b d X → ℕ → Prop
  | done {d : ℕ} {X : Type} (x : X) : Sized B (.ret (d := d) x) 1
  | seq {d : ℕ} {X Y : Type} {p : Short b d X} {q : X → Short b d Y} {u v} :
      Sized B p u → (∀ x, Sized B (q x) v) → Sized B (.seq p q) (u+v+1)
  | tab {d : ℕ} {X Y : Type} [Fintype X] {p : X → Short b d Y} {u} :
      (∀ i, Sized B (p i) u) → Sized B (.tab p) (1+Fintype.card X*u)
  | up {d : ℕ} {X : Type} {p : Short b d X} {u} :
      Sized B p u → Sized B (.up p) u
  | ask {d : ℕ} {p : Word b → Short b d Bool} {u} :
      (∀ w, Sized B (p w) u) → Sized B (.question p) (1+B*u)
  | grow {d : ℕ} {X : Type} {p : Short b d X} {u v} :
      Sized B p u → u ≤ v → Sized B p v

theorem Sized.afterwards {p : Short b d X} (h : Sized B p u) (f : X → Y) :
    Sized B (after p f) (u+2) :=
  .seq h fun _ => .done _

theorem Sized.quant [Fintype X] {p : X → Short b d Bool}
    (h : ∀ i, Sized B (p i) u) : Sized B (quantify p) (askWork B u) := by
  rw [quantify,askWork]
  apply Sized.ask
  intro w
  dsimp only
  split
  · exact (h _).grow (by omega)
  · exact (Sized.done _).grow (by omega)

theorem Sized.all [Fintype X] {p : X → Short b d Bool}
    (h : ∀ i, Sized B (p i) u) : Sized B (forEvery p) (askWork B (u+2)+2) := by
  rw [forEvery]
  exact (Sized.quant (fun i => (h i).afterwards Bool.not)).afterwards Bool.not

theorem counted [Fintype X] [DecidableEq X] {a : ℕ}
    (ι : X → Bits a) (p : X → Short b d Bool) (hp : ∀ i, Sized B (p i) u) :
    Sized B (countBlock ι p) (countWork B a u) := by
  rw [countBlock,countWork]
  apply Sized.afterwards
  apply Sized.grow (Sized.tab (u := askWork B (askWork B
    ((1+2*(a+1)*askWork B (u+2))+2+2)+2)) _)
  · rw [Fintype.card_fin]
  intro i
  rw [testBlock]
  apply Sized.quant
  intro fs
  apply Sized.all
  intro y
  apply Sized.afterwards
  apply Sized.grow (Sized.tab (u := askWork B (u+2)) _)
  · rw [Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (show i.val+1 ≤ a+1 from i.isLt))) _
  intro j
  exact Sized.quant (fun x => (hp x).afterwards _)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K a m s : ℕ}

theorem permission_size (B b : ℕ) (ans : Excl F K a) (U : Finset F) (v : BWord U) :
    Sized B (permit b ans U v) (askWork B 3+2) := by
  rw [permit]
  exact Sized.all (fun _ => Sized.done _)

theorem weight_size (B b : ℕ) (ans : Excl F K a) (U : Finset F) (v : BWord U) :
    Sized B (scoreBlock s m b ans U v) (scoreWork B a) := by
  rw [scoreWork,scoreBlock]
  refine Sized.seq (v := countWork B a (askWork B 3+4)+1)
    (.up (.up (.up (permission_size B b ans U v)))) ?_
  intro ok
  split
  · refine Sized.grow ?_ (Nat.le_succ _)
    apply counted
    intro x
    exact (permission_size B b ans U x.1).afterwards _
  · exact (Sized.done _).grow (by simp [countWork])

theorem record_size (B b : ℕ) (ans : ℕ → Excl F K a) (i : Codes n m s F) (f : Word n → X) :
    Sized B (after (decodeBlock s m b ans i) f) (indexWork B a (Fintype.card F)) := by
  rw [decodeBlock,pairsBlock,indexWork]
  apply Sized.afterwards
  apply Sized.afterwards
  apply Sized.afterwards
  exact Sized.tab fun u => Sized.tab fun y => weight_size _ _ _ _ _



variable {I E : Type} [Fintype I] [DecidableEq I] [CountCode I] [Fintype E] [DecidableEq E] [Nonempty E]

theorem group_size (a : ℕ) (P : I → Short b 4 (Finset E)) (H : Finset E)
    (D M : ℕ) (hp : ∀ i, Sized B (P i) D) (k : ℕ) (Q : I → Short b 4 Bool)
    (hq : ∀ i, Sized B (Q i) (M-k*(D+3))) (hk : k*(D+3) ≤ M) :
    Sized B (groupPlan a P H k Q) (1+k*groupStep B a (Fintype.card E) D M) := by
  induction k generalizing Q with
  | zero => rw [groupPlan,zero_mul]; exact .done _
  | succ k ih =>
    have hh (i : I) := (hq i).grow (Nat.sub_le M _)
    have child (u : E) := ih (fun i => .seq (Q i) fun keep =>
      after (P i) fun V => keep && decide (u ∉ V)) (by
        intro i
        refine (Sized.seq (hq i) (fun _ => (hp i).afterwards _)).grow ?_
        rw [Nat.succ_mul] at hk ⊢
        omega) (by rw [Nat.succ_mul] at hk; omega)
    have row (u : E) : Sized B (freshScore a P H Q u)
        (countWork B a (M+(D+2)+1)) := by
      rw [freshScore]
      apply counted
      exact fun i => Sized.seq (hh i) fun _ => (hp i).afterwards _
    rw [groupPlan,Nat.succ_mul]
    let span := groupStep B a (Fintype.card E) D M
    let head := 1+Fintype.card E*countWork B a (M+(D+2)+1)
    refine (Sized.seq (.up (.up (Sized.quant hh))) (v := head+(1+k*span+2)+1) ?_).grow ?_
    · intro any
      split
      · exact Sized.seq (.tab row) fun f => (child (winner f)).afterwards _
      · exact (Sized.done _).grow (by omega)
    · change askWork B M+(head+(1+k*span+2)+1)+1 ≤ 1+(k*span+span)
      have he : span = askWork B M+head+5 := rfl
      omega

variable {G : Type} [Field G] [Fintype G]
  (φ : Word n → Bool) (a : ℕ) (D : Trail G → I → Short b 4 (Record (Cell G) n))
local instance geqBranch : DecidableEq (Cell G) := Classical.typeDecidableEq _

theorem grid_size (L : ℕ) (hd : ∀ t i, Sized B (D t i) L) (k : ℕ) (t : Trail G) :
    Sized B (gridPlan φ a D k t) (gridWork B a (Fintype.card (Cell G)) n L k) := by
  have cand (h) : Sized B (candPlan φ D h) (askWork B (L+2)) := by
    rw [candPlan]
    exact .up (.up (Sized.quant (fun i => (hd _ i).afterwards _)))
  have choose (h) : Sized B (choosePlan a D h) (chooseWork B a (Fintype.card (Cell G)) n L) := by
    rw [choosePlan,chooseWork]
    apply group_size
    · exact fun i => (hd _ i).afterwards _
    · intro i
      rw [Nat.add_sub_cancel]
      exact (hd _ i).afterwards _
    · exact Nat.le_add_left ..
  induction k generalizing t with
  | zero =>
    rw [gridPlan,gridWork,zero_add,one_mul]
    exact (cand _).grow (by omega)
  | succ k ih =>
    let u := chooseWork B a (Fintype.card (Cell G)) n L
    let v := gridWork B a (Fintype.card (Cell G)) n L k
    rw [gridPlan]
    refine (Sized.seq (cand t) (v := u+v+1) ?_).grow ?_
    · intro ok
      split
      · exact (Sized.done _).grow (by omega)
      · exact Sized.seq (choose t) fun _ => ih _
    · dsimp only [u,v,gridWork]
      rw [Nat.succ_mul (k+1)]
      omega

theorem all_branches (l B : ℕ) (φ : Ver l) (e : Responses l) :
    Sized B (program l φ e) (scheduleWork l B) := by
  rw [program,scheduleWork]
  apply grid_size
  exact fun _ _ => record_size _ _ _ _ _

end
end Om
