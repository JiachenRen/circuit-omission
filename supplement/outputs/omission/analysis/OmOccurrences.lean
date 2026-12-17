import OmClocked

/- Research follow-up to the clocked reduction. Programs are chosen at
   occurrences of a question, not by looking up a truth table. Recoding
   the short words is allowed. Within a run the machine computes the child
   result at each possible input. The error bound only requires runs on good
   tapes. A separate complexity argument must bound time on every tape. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l t n : ℕ} {R : Type} [Fintype R] {a : Oracle}

def machineTest (L : Layer (resize l) R a t) (p : Engine (guess l)) (r : R)
    (hl : 2^512 ≤ l) :=
  let C := buildShort l p
  let f := fun w => ev a L.prev C w 0
  let e := compiledAnswers L (inner_scale l hl) (instanceNet _ C) r
  interp (brute _) (program (resize l) f e)

theorem machineTest_iff (L : Layer (resize l) R a t) (p : Engine (guess l)) (r : R)
    (hl : 2^512 ≤ l) (hc : capacity L (clockCost l p.width p.ticks))
    (hg : ¬ violates (stage L) r) :
    machineTest L p r hl = true ↔ ∃ w, execute a L.prev p w = true := by
  have hs := inner_scale l hl
  have he := build_ok L hs _ hc _ _ (short_clock_size l p) (fun _ => rfl)
  rw [machineTest]
  rw [program_eq _ hs _ (brute_exact _ _),history_decides _ hs _ _ (compiled_legal L hs _ _ he r hg)]
  let f := execute a L.prev p
  simp only [short_clock_exact l p a L.prev f (fun _ => rfl)]
  rw [padShort,trial_exact]
  simp [agrees,f]

variable (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)
    (hl : 2^512 ≤ l) (v : Fin 8 → R)

/-- The universal test over a machine's inputs is a specification of its
    computed function. It does not enumerate those inputs at runtime. -/
def conducted : {d : ℕ} → {X : Type} → Short (guess l) d X → X → Prop
  | _,_,.ret x,y => y = x
  | _,_,.seq p q,y => ∃ x, conducted p x ∧ conducted (q x) y
  | _,_,@Short.tab _ _ _ _ _ p,y => ∀ i, conducted (p i) (y i)
  | _,_,.up p,y => conducted p y
  | d+1,_,.question p,y =>
    ∃ h : d < 7,
      let j := (⟨d,h⟩ : Fin 7).succ
      let L := Lo (priorCoins v j)
      ∃ (m : Engine (guess l)) (u : Word (guess l) ≃ Word (guess l)),
        capacity L (clockCost l m.width m.ticks) ∧
        (∀ w, conducted (p (u w)) (execute a L.prev m w)) ∧
        y = machineTest L m (v j) hl

def allGood := ¬∃ i, violates (schedule Top Lo (priorCoins v i)) (v i)

theorem occurrence_exact (hg : allGood Top Lo v) {d : ℕ} {X : Type}
    (q : Short (guess l) d X) (y : X) (hy : conducted Lo hl v q y) :
    y = interp (brute _) q := by
  induction q with
  | ret x => rw [conducted] at hy; rw [interp]; exact hy
  | seq p q ih jh =>
    rw [conducted] at hy
    obtain ⟨x,hx,he⟩ := hy
    rw [interp,← ih x hx]
    exact jh x y he
  | tab p ih =>
    rw [conducted] at hy
    rw [interp]
    exact funext fun i => ih i (y i) (hy i)
  | up p ih => rw [interp]; exact ih y hy
  | @question d p ih =>
    rw [conducted] at hy
    obtain ⟨h,m,u,hc,hw,rfl⟩ := hy
    let i : Fin 7 := ⟨d,h⟩
    let L := Lo (priorCoins v i.succ)
    have good : ¬violates (stage L) (v i.succ) := by
      intro bad
      exact hg ⟨i.succ,by rw [schedule_succ]; exact bad⟩
    apply Bool.eq_iff_iff.mpr
    rw [machineTest_iff L m _ hl hc good,interp,brute_exact _ (d+1) d (by omega)]
    have e (w) := ih (u w) _ (hw w)
    exact ⟨fun ⟨w,h⟩ => ⟨u w,(e w).symm.trans h⟩,fun ⟨w,h⟩ => by
      refine ⟨u.symm w,(e _).trans ?_⟩
      rwa [u.apply_symm_apply]⟩


/-- The test result may be arbitrary on tapes already charged for an
    illegal answer. Even on good tapes, different occurrences of equal
    predicates may be implemented by different register programs. -/
theorem occurrence_search [DecidableEq R] (hn : n ≤ 2^l) (C : Net n 1)
    (test : (Fin 8 → R) → ℕ → Word n → Bool)
    (ho : capacity Top (prefixCost (2^l) n (cost C)))
    (runs : ∀ v, allGood Top Lo v → ∀ k, k ≤ n → ∀ x, conducted Lo hl v
      (program l (trial hn (fun y => ev a Top.prev C y 0) k x)
        (compiledAnswers Top (enough hl) (restrictions hn C k x) (v 0))) (test v k x)) :
    2^t * (univ.filter fun v : Fin 8 → R =>
      ¬ (ev a Top.prev C (prefixScan (test v) n) 0 = true ↔ ∃ y, ev a Top.prev C y 0 = true)).card ≤
      Fintype.card R ^ 8 := by
  apply le_trans _ (simultaneous_eight a t (schedule Top Lo))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro w hw
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra hg
  apply (mem_filter.mp hw).2
  apply scan_exact (fun y => ev a Top.prev C y 0) (test w)
  intro k hk x
  have b := build_ok Top (enough hl) _ ho _ _ (prefix_cost hn C k x)
    (trial_net a Top.prev hn C k x)
  have hg0 : ¬violates (stage Top) (w 0) := by
    intro bad
    exact hg ⟨0,by simpa [priorCoins,schedule] using bad⟩
  have h := compiled_legal Top (enough hl) _ _ b (w 0) hg0
  rw [occurrence_exact Top Lo hl w hg _ _ (runs w hg k hk x),
    program_eq _ (enough hl) _ (brute_exact _ _),restrictions,history_decides _ (enough hl) _ _ h]
  exact trial_exact hn (fun y => ev a Top.prev C y 0) k x

end
end Om
