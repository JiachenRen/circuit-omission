import OmCircuitCode
import OmPrograms

/- One fixed executable pair. Each generator appears with every clock
   and every initial cutoff, so a bounded family loses arbitrarily late. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 1800

def roster (i : ℕ) : SourceQ :=
  let p := i.unpair
  let q := p.1.unpair
  let t := p.2.unpair
  ⟨q.1,q.2,fun n => readCircuit (readProgram t.1 t.2 n)⟩

def fixedTape : Tape := tapeQ roster
def fixedMenu : Table := menuQ roster

def bitA (s : StreamB) := fixedTape (asPoint s)
def bitB (s : StreamB) (i : ℕ) : Bool :=
  match readD s with
  | none => false
  | some c =>
    if h : i < width c.r then decide (fixedMenu c ⟨i,h⟩ = 1) else false

theorem bitA_ok {n} (x : Word n) : bitA (List.ofFn x) = fixedTape ⟨n,x⟩ := by
  apply congrArg fixedTape
  apply Sigma.ext (List.length_ofFn ..)
  have aux (w : List Bool) (hw : w.length = n) (f : Word n)
      (he : ∀ i : Fin w.length, w.get i = f (Fin.cast hw i)) : HEq w.get f := by
    subst n
    exact heq_of_eq (funext he)
  apply aux _ (List.length_ofFn ..)
  intro i
  simp
  rfl

theorem bitB_ok (c : Description) (i : Fin (width c.r)) :
    bitB (encodeNet c.net) i.val = decide (fixedMenu c i = 1) := by
  simp [bitB,readD_ok]

def generatedQ (p : ℕ → CircuitQ) :=
  ∃ f : ℕ → ℕ, Nat.Primrec f ∧ ∀ n, readCircuit (f n) = p n

theorem roster_complete {p : ℕ → CircuitQ} (hp : generatedQ p) (b start : ℕ) :
    ∃ i, roster i = ⟨b,start,p⟩ := by
  obtain ⟨f,hf,h⟩ := hp
  obtain ⟨k,c,hc⟩ := program_codes hf
  refine ⟨Nat.pair (Nat.pair b start) (Nat.pair k c),?_⟩
  simp only [roster,Nat.unpair_pair,hc _ le_rfl,h]

def marks (n : ℕ) := ∃ x : Word n, fixedTape ⟨n,x⟩ = true

def succeedsQ (p : ℕ → CircuitQ) (n : ℕ) :=
  let u := chance (semantics (p n)) fixedTape fixedMenu
  (marks n → 2/3 ≤ u) ∧ (¬marks n → u ≤ 1/3)

theorem failed_run (p : ℕ → CircuitQ) (n : ℕ)
    (h : lose (semantics (p n)) n fixedTape fixedMenu) : ¬succeedsQ p n := by
  rintro ⟨yes,no⟩
  rcases h with ⟨hn,h⟩|⟨hn,h⟩
  · have hh := no (by rintro ⟨x,hx⟩; rw [hn] at hx; contradiction)
    linarith
  · exact (not_le_of_gt h) (yes hn)

theorem fixed_separation :
    sparse fixedTape ∧ (∀ c, Legal (valueD fixedTape c) (fixedMenu c)) ∧
    ∀ p : ℕ → CircuitQ, generatedQ p → ∀ b s : ℕ,
      (∀ n, s < n → inClock (p n) (n^(b+1)) = true) →
      ∀ k, ∃ n, k < n ∧ ¬ succeedsQ p n := by
  have h := circuit_diagonal roster
  refine ⟨h.1,h.2.1,?_⟩
  intro p hp b s ht k
  obtain ⟨i,hi⟩ := roster_complete hp b (max s k)
  have ok : ∀ n, (roster i).start < n →
      inClock ((roster i).generate n) (n^((roster i).exp+1)) = true := by
    rw [hi]
    exact fun n hn => ht n ((max_lt_iff.mp hn).1)
  obtain ⟨n,hn,hl⟩ := clocked_loss roster i ok
  rw [hi] at hn hl
  exact ⟨n,(max_lt_iff.mp hn).2,failed_run p n hl⟩

theorem unambiguous (n : ℕ) :
    (marks n ↔ ∃ x : Word n, bitA (List.ofFn x) = true) ∧
    ∀ x y : Word n, bitA (List.ofFn x) = true → bitA (List.ofFn y) = true → x = y := by
  simp only [bitA_ok]
  exact ⟨Iff.rfl,fixed_separation.1 n⟩

end
end Om
