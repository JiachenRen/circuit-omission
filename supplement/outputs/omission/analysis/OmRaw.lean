import OmUniform

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- Direct table version. The lower-level interfaces are defined by
   substitution from completed runs, independently of any bit back end.
   The argument assumes only legal answers on the actual circuit models. -/
abbrev Raw (l : ℕ) := Net (wires l) (width (wires l)) → Bits (width (wires l))

def rawLaw (a b : Oracle) (T : Raw l) :=
  ∀ C, Legal (asBits a b C) (T C)

def rawAnswers (hl : 512 ≤ l) (T : Raw l) (p : Net (2^l) 1) : Responses l :=
  fun h c U A =>
    let g := instanceNet l p
    T (submitNet (slots l hl) (g.checks h) c (g.hashes U A))

theorem raw_legal (hl : 512 ≤ l) (a b : Oracle) (T : Raw l) (ht : rawLaw a b T)
    (p : Net (2^l) 1) (f : Ver l) (hp : ∀ y, ev a b p y 0 = f y) :
    legalFor l hl f (rawAnswers hl T p) := by
  intro h _ c U A hu
  let g := instanceNet l p
  let C := submitNet (slots l hl) (g.checks h) c (g.hashes U A)
  have he : asBits a b (g.hashes U A) = hashReport (space l) U A := by
    apply hash_exact
    rw [large_size l hl,hu]
    exact (numeric_budget l hl).2.2.2.2.2.1
  have hq : asBits a b C =
      query (slots l hl) (batch (ordering l) (remaining f h)) c (hashReport (space l) U A) := by
    rw [← he]
    exact submit_exact _ _ _ _ _ _ _
      (fun i x => check_eq a b x (ordering l) (small_size l).le p f hp h i)
  rw [← hq]
  exact ht C

def lowerRun (hl : 2^512 ≤ l) (a b : Oracle) (T : Raw (resize l))
    (C : Net (2^resize l) 1) :=
  interp (brute _) (program (resize l) (fun z => ev a b C z 0)
    (rawAnswers (inner_scale l hl) T C))

theorem lower_correct (hl : 2^512 ≤ l) (a b : Oracle) (T : Raw (resize l))
    (ht : rawLaw a b T) (C : Net (2^resize l) 1) :
    lowerRun hl a b T C = true ↔ ∃ z, ev a b C z 0 = true := by
  have hs := inner_scale l hl
  rw [lowerRun,program_eq _ hs _ (brute_exact _ _)]
  exact history_decides _ hs _ _ (raw_legal hs a b T ht C _ (fun _ => rfl))

structure TableInput (n l : ℕ) where
  a : Oracle
  C : Net n 1
  α : Alphabet l
  hl : 2^512 ≤ l
  hn : n ≤ 2^l
  outer : Raw l
  inner : Fin 7 → Raw (resize l)

variable (J : TableInput n l) {d : ℕ}

def targetAt (x : Boundary n) : Ver l :=
  trial J.hn (fun y => ev J.a J.a J.C y 0) x.1.val x.2

def responsesAt (x : Boundary n) : Responses l :=
  rawAnswers (enough J.hl) J.outer (trialNet J.hn J.C x.1.val x.2)

abbrev Known (n l : ℕ) := Boundary n → Answers l

def earlierRaw (r : Known n l) (d : ℕ) : PriorRead n l d :=
  fun _ _ x q => r x q

def adapter (r : Known n l) (d : ℕ) :=
  interfaceAt J.α (enough J.hl) (targetAt J) (responsesAt J) (earlierRaw r d)

/-- This is recursion on depth, never a loop over the table of tickets.
    A call at height d sees only the function computed at smaller heights. -/
def dispatchRaw : ℕ → Known n l
  | 0 => fun _ {_} _ => false
  | d+1 => fun x {j} q =>
      if j = d then
        lowerRun J.hl J.a (adapter J (dispatchRaw d) j)
          (J.inner ⟨j,ticket_levels q⟩) (verifierNet J.α (enough J.hl) x q)
      else dispatchRaw d x q

def legalStack :=
  rawLaw J.a J.a J.outer ∧ ∀ i : Fin 7,
    rawLaw J.a (adapter J (dispatchRaw J i.val) i.val) (J.inner i)

theorem raw_persistent (x : Boundary n) (q : Ticket l d) (m : ℕ) (h : d < m) :
    dispatchRaw J m x q = dispatchRaw J (d+1) x q := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = d
    · rw [e]
    · rw [dispatchRaw]
      dsimp only
      rw [if_neg (Ne.symm e)]
      exact ih (by omega)

theorem raw_substitution (x : Boundary n) (q : Ticket l d) (z : Word (2^resize l)) :
    ev J.a (adapter J (dispatchRaw J d) d) (verifierNet J.α (enough J.hl) x q) z 0 =
      padShort l (bodyValue J.α (targetAt J x) (responsesAt J x) (dispatchRaw J 7 x) q) z := by
  apply short_clock_exact _ _ _ _ _
  intro w
  rw [specialize_ok]
  refine built_body J.α (enough J.hl) _ _ _ (earlierRaw (dispatchRaw J d) d)
    (dispatchRaw J 7 x) x ?_ q w
  intro j hj p
  exact (raw_persistent J x p d hj).trans (raw_persistent J x p 7 (ticket_levels p)).symm

def tableRun (x : Boundary n) : SourceRun l :=
  ⟨J.α,J.hl,targetAt J x,responsesAt J x,dispatchRaw J 7 x⟩

theorem tickets_correct (ok : legalStack J) (x : Boundary n) :
    solvesTickets (tableRun J x) := by
  intro d q
  let i : Fin 7 := ⟨d,ticket_levels q⟩
  change dispatchRaw J 7 x q = true ↔ _
  rw [raw_persistent J x q _ i.isLt,dispatchRaw]
  dsimp only
  rw [if_pos rfl]
  rw [lower_correct J.hl _ _ _ (ok.2 i)]
  simp only [raw_substitution,padShort,trial_exact]
  simp [agrees,tableRun]

def uniformTest (k : ℕ) (x : Word n) :=
  if h : k ≤ n then ticketSearch (dispatchRaw J 7 (⟨k,Nat.lt_succ_of_le h⟩,x)) else false

theorem uniform_prefix (ok : legalStack J) (k : ℕ) (hk : k ≤ n) (x : Word n) :
    uniformTest J k x = true ↔
      ∃ y, ev J.a J.a J.C y 0 = true ∧ agrees k x y := by
  let b : Boundary n := (⟨k,Nat.lt_succ_of_le hk⟩,x)
  let K := tableRun J b
  have v : legalFor l (enough J.hl) K.φ K.table :=
    raw_legal (enough J.hl) J.a J.a J.outer ok.1 _ _
      (trial_net _ _ J.hn J.C k x)
  have hs := source_exact K (tickets_correct J ok b) (driver_done K)
  rw [uniformTest,dif_pos hk]
  change ticketSearch K.issue = true ↔ _
  rw [hs,program_eq _ (enough J.hl) _ (brute_exact _ _),
    history_decides _ (enough J.hl) _ _ v]
  exact trial_exact J.hn (fun y => ev J.a J.a J.C y 0) k x

/-- Every legal choice at all eight levels suffices. No program,
    truth table for the short predicates or gate compiler is a premise. -/
theorem uniform_witness (ok : legalStack J) :
    ev J.a J.a J.C (prefixScan (uniformTest J) n) 0 = true ↔ ∃ y, ev J.a J.a J.C y 0 = true :=
  scan_exact (fun y => ev J.a J.a J.C y 0) (uniformTest J) (uniform_prefix J ok)

end
end Om
