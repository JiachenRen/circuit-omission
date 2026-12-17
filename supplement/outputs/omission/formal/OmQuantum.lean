import OmInteger

/- A finite circuit model with no numerical oracle. Each timed step
   makes one query (possibly a dummy identity) followed by a reversible
   or paired Hadamard gate. Control words can be any address on the
   permitted tape or table. Invalid time bounds default to rejection. -/
namespace Om
open ListSearch Finset
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 1650

structure CircuitQ where
  d : ℕ
  input : Fin d
  program : List (Instruction (Fin d))
  accept : Finset (Fin d)

def startZ (p : CircuitQ) (i : Fin p.d) : ℤ := if i = p.input then 1 else 0

theorem start_norm (p : CircuitQ) : mass (scaleVec 1 (startZ p)) = 1 := by
  simp [mass,scaleVec,startZ,apply_ite Complex.normSq]

noncomputable def semantics (p : CircuitQ) : TestQ :=
  ⟨p.d,scaleVec 1 (startZ p),start_norm p,p.program.map toRound,p.accept⟩

def answerBit (a : Tape) (y : Table) : Address → Bool
  | .inl x => a x
  | .inr ⟨c,i⟩ => decide (y c i = 1)

def measureQ (p : CircuitQ) (a : Tape) (y : Table) :=
  scaledVote p.accept (pathVector (startZ p) (answerBit a y) p.program)

theorem measured (p : CircuitQ) (a : Tape) (y : Table) :
    |(measureQ p a y : ℝ) - 96*chance (semantics p) a y| ≤ 1 := by
  have he : answerBit a y = joined a y := by funext i; cases i <;> rfl
  rw [measureQ,he]
  exact meter_bound p.accept (startZ p) _ p.program (start_norm p)

def atCost : Address → ℕ
  | .inl x => x.1
  | .inr ⟨c,_⟩ => cost c.net

theorem atCost_eq (u : Address) : atCost u = spanQ u := by cases u <;> rfl

def inClock (p : CircuitQ) (k : ℕ) : Bool :=
  decide (p.program.length ≤ k) && p.program.all fun r =>
    decide (∀ i, atCost (r.1.addr i) ≤ k)

theorem clock_iff (p : CircuitQ) (k : ℕ) :
    inClock p k = true ↔ boundedQ (semantics p) k := by
  simp only [inClock,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,atCost_eq,
    boundedQ,semantics,List.length_map]
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact h v hv
  · exact fun h => ⟨h.1,fun v hv => h.2 (toRound v) (List.mem_map.mpr ⟨v,hv,rfl⟩)⟩

def rejectQ : CircuitQ := ⟨1,0,[],∅⟩

def limitQ (p : CircuitQ) (k : ℕ) := if inClock p k then p else rejectQ

theorem limit_ok (p : CircuitQ) (k : ℕ) : boundedQ (semantics (limitQ p k)) k := by
  rw [← clock_iff,limitQ]
  split
  · assumption
  · simp [inClock,rejectQ]

structure SourceQ where
  exp : ℕ
  start : ℕ
  generate : ℕ → CircuitQ

def timed (F : SourceQ) (n : ℕ) := limitQ (F.generate n) (n^(F.exp+1))

noncomputable def asClock (F : SourceQ) : ClockQ :=
  ⟨fun n => semantics (timed F n), F.exp+1,Nat.succ_pos _,F.start,fun _ _ => limit_ok _ _⟩

def asJob (F : SourceQ) : JobQ :=
  ⟨F.exp+1,F.start,fun n => measureQ (timed F n)⟩

def tapeQ (F : ℕ → SourceQ) := diagonalTape (asJob ∘ F)
def menuQ (F : ℕ → SourceQ) := diagonalMenu (asJob ∘ F)

theorem circuit_diagonal (F : ℕ → SourceQ) :
    sparse (tapeQ F) ∧ (∀ c, Legal (valueD (tapeQ F) c) (menuQ F c)) ∧
    ∀ i, ∃ n, (F i).start < n ∧ lose (semantics (timed (F i) n)) n (tapeQ F) (menuQ F) :=
  effective_diagonal (asClock ∘ F) (asJob ∘ F) fun _ =>
    ⟨rfl,rfl,fun _ _ _ => measured _ _ _⟩

theorem clocked_loss (F : ℕ → SourceQ) (i : ℕ)
    (h : ∀ n, (F i).start < n → inClock ((F i).generate n) (n^((F i).exp+1)) = true) :
    ∃ n, (F i).start < n ∧ lose (semantics ((F i).generate n)) n (tapeQ F) (menuQ F) := by
  obtain ⟨n,hn,hl⟩ := (circuit_diagonal F).2.2 i
  rw [timed,limitQ,if_pos (h n hn)] at hl
  exact ⟨n,hn,hl⟩

end
end Om
