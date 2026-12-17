import OmPrices

/- A bound on evaluation of the actual short-test syntax at both scales.
   A tabulation pays for every entry. Each question charges B times
   the most expensive body, with B = 1 for one symbolic evaluation and
   B the number of guesses for the last exhaustive evaluation. A local
   operation is one unit. Its bit cost is a separate obligation. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 1550
set_option linter.unusedSectionVars false
variable {b j : ℕ} {X Y : Type} (S : Dispatch b) (B : ℕ)

def visits : {d : ℕ} → {U : Type} → Short b d U → ℕ
  | _,_,.ret _ => 1
  | _,_,.seq p q => visits p + visits (q (interp S p)) + 1
  | _,_,@Short.tab _ _ _ _ _ p => 1 + ∑ i, visits (p i)
  | _,_,.up p => visits p
  | _,_,.question p => 1+B*univ.sup (fun w => visits (p w))

theorem after_visits (p : Short b j X) (f : X → Y) :
    visits S B (after p f) = visits S B p + 2 := by
  rw [after,visits,visits]

theorem tab_visits [Fintype X] (p : X → Short b j Y) {N : ℕ}
    (h : ∀ i, visits S B (p i) ≤ N) :
    visits S B (.tab p) ≤ 1 + Fintype.card X * N := by
  rw [visits]
  apply Nat.add_le_add_left
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans (by simp)

def askWork (B n : ℕ) := 1+B*(n+1)

theorem quantify_visits [Fintype X] (p : X → Short b j Bool) {N : ℕ}
    (h : ∀ i, visits S B (p i) ≤ N) :
    visits S B (quantify p) ≤ askWork B N := by
  rw [quantify,visits,askWork]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply Finset.sup_le
  intro w _
  dsimp only
  split
  · exact (h _).trans (by omega)
  · rw [visits]; omega

theorem universal_visits [Fintype X] (p : X → Short b j Bool) {N : ℕ}
    (h : ∀ i, visits S B (p i) ≤ N) :
    visits S B (forEvery p) ≤ askWork B (N+2) + 2 := by
  rw [forEvery,after_visits]
  exact Nat.add_le_add_right (quantify_visits _ _ _ (fun i => by
    rw [after_visits]; exact Nat.add_le_add_right (h i) _)) _

def countWork (B a N : ℕ) :=
  1 + (a+1) * askWork B (askWork B ((1+2*(a+1)*askWork B (N+2))+2+2)+2) + 2

theorem count_visits [Fintype X] [DecidableEq X] {a : ℕ}
    (ι : X → Bits a) (p : X → Short b j Bool) {N : ℕ}
    (h : ∀ i, visits S B (p i) ≤ N) :
    visits S B (countBlock ι p) ≤ countWork B a N := by
  rw [countBlock,after_visits,countWork]
  apply Nat.add_le_add_right
  refine (tab_visits S B (fun k : Fin (a+1) => testBlock ι p k.val)
    (N := askWork B (askWork B (1+2*(a+1)*askWork B (N+2)+2+2)+2)) ?_).trans
    (by rw [Fintype.card_fin])
  intro k
  change visits S B (testBlock ι p k.val) ≤ _
  rw [testBlock]
  apply quantify_visits
  intro maps
  apply universal_visits
  intro y
  rw [after_visits]
  apply Nat.add_le_add_right
  apply (tab_visits S B _ (N := askWork B (N+2)) ?_).trans
  · rw [Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (show k.val+1 ≤ a+1 from k.isLt))) _
  · intro i
    apply quantify_visits
    intro x
    rw [after_visits]
    exact Nat.add_le_add_right (h x) _


def scoreWork (B a : ℕ) := (askWork B 3 + 2) + countWork B a (askWork B 3+4) + 2

def indexWork (B a q : ℕ) := 1+q*(1+q*scoreWork B a)+6

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K a m s : ℕ}

theorem permit_visits (e : Excl F K a) (U : Finset F) (v : BWord U) :
    visits S B (permit b e U v) ≤ askWork B 3 + 2 := by
  rw [permit]
  exact universal_visits S B _ (N := 1) (fun _ => le_rfl)

theorem score_visits (e : Excl F K a) (U : Finset F) (v : BWord U) :
    visits S B (scoreBlock s m b e U v) ≤ scoreWork B a := by
  rw [scoreBlock,visits,scoreWork]
  rw [visits,visits,visits]
  have h := permit_visits S B e U v
  split
  · have hc := count_visits S B (label a) (fun x : Pt s m U =>
      after (permit b e U x.1) fun good =>
        good && decide (x.2.val < s^(Fintype.card (Blk U) - WeightedPredictor.dist v x.1)))
      (N := askWork B 3+4) (fun x => by
        rw [after_visits]
        have := permit_visits S B e U x.1
        omega)
    exact (Nat.add_le_add_right (Nat.add_le_add h hc) 1).trans (by omega)
  · exact (Nat.add_le_add_right (Nat.add_le_add h (le_rfl : 1 ≤ 1)) 1).trans (by omega)

theorem index_visits {n : ℕ} (e : ℕ → Excl F K a) (i : Codes n m s F) (f : Word n → Y) :
    visits S B (after (decodeBlock s m b e i) f) ≤
      indexWork B a (Fintype.card F) := by
  rw [after_visits,decodeBlock,after_visits,pairsBlock,after_visits,indexWork]
  have h := tab_visits S B (fun u : F => Short.tab fun y =>
    scoreBlock s m b (e i.1) (insert u (ptsSet i.2.1)) (blockWord (ptsSet i.2.1) (ptsVal i.2.1) u y))
    (N := 1 + Fintype.card F * scoreWork B a) (fun _ =>
      tab_visits _ _ _ (fun _ => score_visits _ _ _ _ _))
  omega


def groupStep (B a e D M : ℕ) :=
  askWork B M + (1 + e * countWork B a (M+(D+2)+1)) + 5

variable {I E : Type} [Fintype I] [DecidableEq I] [CountCode I] [Fintype E] [DecidableEq E] [Nonempty E]

theorem group_visits (a : ℕ) (P : I → Short b 4 (Finset E)) (H : Finset E)
    (D M : ℕ) (hp : ∀ i, visits S B (P i) ≤ D) (k : ℕ) (Q : I → Short b 4 Bool)
    (hq : ∀ i, visits S B (Q i) + k*(D+3) ≤ M) :
    visits S B (groupPlan a P H k Q) ≤ 1+k*groupStep B a (Fintype.card E) D M := by
  induction k generalizing Q with
  | zero => rw [groupPlan,visits,zero_mul,add_zero]
  | succ k ih =>
    have h (i : I) : visits S B (Q i) ≤ M := (Nat.le_add_right _ _).trans (hq i)
    have h1 := quantify_visits S B Q h
    have h2 := tab_visits S B (freshScore a P H Q) (N := countWork B a (M+(D+2)+1)) (by
      intro u
      rw [freshScore]
      apply count_visits
      intro i
      rw [visits,after_visits]
      exact Nat.add_le_add_right (Nat.add_le_add (h _) (Nat.add_le_add_right (hp _) _)) _)
    have ih' (u : E) := ih (fun i => .seq (Q i) fun keep =>
      after (P i) fun V => keep && decide (u ∉ V)) (by
        intro i
        rw [visits,after_visits]
        have hm := hq i
        rw [Nat.succ_mul] at hm
        have := hp i
        omega)
    rw [groupPlan,visits,visits,visits,Nat.succ_mul]
    split
    · rw [visits]
      dsimp only
      rw [after_visits]
      exact (Nat.add_le_add_right (Nat.add_le_add h1
        (Nat.add_le_add_right (Nat.add_le_add h2
          (Nat.add_le_add_right (ih' _) 2)) 1)) 1).trans (by
            generalize k*groupStep B a (Fintype.card E) D M = u
            unfold groupStep
            omega)
    · apply (Nat.add_le_add_right (Nat.add_le_add h1 (le_rfl : 1 ≤ 1)) 1).trans
      generalize k*groupStep B a (Fintype.card E) D M = u
      unfold groupStep
      omega


def chooseWork (B a e n L : ℕ) :=
  1+n^2*groupStep B a e (L+2) (L+2 + n^2*(L+2+3))

def gridWork (B a e n L k : ℕ) :=
  (k+1)*(askWork B (L+2)+chooseWork B a e n L+3)

variable {n : ℕ} {G : Type} [Field G] [Fintype G]
  (φ : Word n → Bool) (a : ℕ) (D : Trail G → I → Short b 4 (Record (Cell G) n))
local instance geqVisit : DecidableEq (Cell G) := Classical.typeDecidableEq _

theorem cand_visits (L : ℕ) (hd : ∀ t i, visits S B (D t i) ≤ L) (t : Trail G) :
    visits S B (candPlan φ D t) ≤ askWork B (L+2) := by
  rw [candPlan,visits,visits]
  apply quantify_visits
  intro i
  rw [after_visits]
  exact Nat.add_le_add_right (hd _ _) _

theorem choose_visits (L : ℕ) (hd : ∀ t i, visits S B (D t i) ≤ L) (t : Trail G) :
    visits S B (choosePlan a D t) ≤ chooseWork B a (Fintype.card (Cell G)) n L := by
  rw [choosePlan,chooseWork]
  apply group_visits
  · intro i
    rw [after_visits]
    exact Nat.add_le_add_right (hd _ _) _
  · intro i
    rw [after_visits]
    exact Nat.add_le_add_right (Nat.add_le_add_right (hd _ _) _) _

theorem grid_visits (L : ℕ) (hd : ∀ t i, visits S B (D t i) ≤ L) (k : ℕ) (t : Trail G) :
    visits S B (gridPlan φ a D k t) ≤ gridWork B a (Fintype.card (Cell G)) n L k := by
  induction k generalizing t with
  | zero =>
    rw [gridPlan,gridWork,zero_add,one_mul]
    have := cand_visits S B φ D L hd t
    omega
  | succ k ih =>
    have h := cand_visits S B φ D L hd t
    have hc := choose_visits S B a D L hd t
    rw [gridPlan,visits,gridWork,Nat.succ_mul]
    split
    · exact (Nat.add_le_add_right (Nat.add_le_add h (le_rfl : 1 ≤ 1)) 1).trans (by omega)
    · rw [visits]
      exact (Nat.add_le_add_right (Nat.add_le_add h
        (Nat.add_le_add_right (Nat.add_le_add hc (ih _)) 1)) 1).trans (by rw [gridWork]; omega)

def scheduleWork (l B : ℕ) :=
  gridWork B (space l) (Fintype.card (Cell (Small l))) (2^l)
    (indexWork B (space l) (Fintype.card (Large l))) (Fintype.card (Small l)/(2*(2^l)^2))

theorem schedule_bound (l : ℕ) (S : Dispatch (guess l)) (B : ℕ)
    (f : Ver l) (e : Responses l) :
    visits S B (program l f e) ≤ scheduleWork l B := by
  rw [program,scheduleWork]
  apply grid_visits
  exact fun t i => index_visits S B _ i _


set_option maxHeartbeats 3700000

theorem count_poly {w a v : ℕ → ℕ} (hw : Poly w) (ha : Poly a) (hv : Poly v) :
    Poly (fun m => countWork (w m) (a m) (v m)) := by
  simp only [countWork,askWork]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

theorem index_poly {w a q : ℕ → ℕ} (hw : Poly w) (ha : Poly a) (hq : Poly q) :
    Poly (fun m => indexWork (w m) (a m) (q m)) := by
  simp only [indexWork,scoreWork,askWork]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply count_poly | apply Poly.const

theorem grid_poly {w a e n v k : ℕ → ℕ} (hw : Poly w) (ha : Poly a) (he : Poly e)
    (hn : Poly n) (hv : Poly v) (hk : Poly k) :
    Poly (fun m => gridWork (w m) (a m) (e m) (n m) (v m) (k m)) := by
  simp only [gridWork,chooseWork,groupStep,askWork,sq]
  repeat' first | assumption | apply Poly.plus | apply Poly.times | apply count_poly | apply Poly.const

theorem schedule_poly {l w : ℕ → ℕ} (hl : ∀ i, 512 ≤ l i)
    (hn : Poly (fun i => 2^l i)) (hw : Poly w) :
    Poly (fun i => scheduleWork (l i) (w i)) := by
  have hq : Poly (fun i => Fintype.card (Small (l i))) := by
    simp only [small_size,pow_add,mul_comm 5 (l _),pow_mul]
    exact Poly.times (poly_power _ hn 5) (Poly.const _)
  have hg : Poly (fun i => Fintype.card (Large (l i))) := by
    simp only [large_size _ (hl _),mul_comm 80 (l _),pow_mul]
    exact poly_power _ hn 80
  have hc : Poly (fun i => Fintype.card (Cell (Small (l i)))) := by
    simp only [Cell,Fintype.card_prod]
    exact Poly.times hq hq
  have ha : Poly (fun i => space (l i)) :=
    Poly.times (Poly.const _) (poly_power l (Poly.bound (fun i => below_power (l i)) hn) 3)
  exact grid_poly hw ha hc hn (index_poly hw ha hg)
    (Poly.bound (fun _ => Nat.div_le_self _ _) hq)

theorem resize_poly {l : ℕ → ℕ} (hl : ∀ i, 512 ≤ l i)
    (hn : Poly (fun i => 2^l i)) : Poly (fun i => 2^resize (l i)) := by
  have hh := Poly.bound (fun i => below_power (l i)) hn
  apply Poly.bound _ (Poly.times (Poly.const (2^112)) (poly_power _ (Poly.times hh (Poly.const 2)) 9))
  intro i
  have := hl i
  rw [resize,pow_add,mul_comm 9,pow_mul,pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2
    (show l i ≠ 0 by omega))) _)

/-- The weight per outer question allows one full smaller run, with
    all word guesses explicitly charged at the smaller scale. -/
def innerWork (l : ℕ) := scheduleWork (resize l) (2^guess (resize l))

def totalWork (l n : ℕ) := (n+1) * (scheduleWork l (innerWork l + 1)+1)

theorem nested_poly {l n : ℕ → ℕ} (hl : ∀ i, 2^512 ≤ l i)
    (hn : Poly (fun i => 2^l i)) (hv : Poly n) :
    Poly (fun i => totalWork (l i) (n i)) := by
  have hp := fun i => enough (hl i)
  have hB := Poly.bound (fun i => Nat.pow_le_pow_right (by decide : 0 < 2)
    (shrink_twice (l i) (hl i))) hn
  have hi := schedule_poly (l := fun i => resize (l i)) (fun i => inner_scale _ (hl i))
    (resize_poly hp hn) hB
  exact Poly.times (Poly.plus hv (Poly.const 1)) (Poly.plus
    (schedule_poly hp hn (Poly.plus hi (Poly.const 1))) (Poly.const 1))

end
end Om
