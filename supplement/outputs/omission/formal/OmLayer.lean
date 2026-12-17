import OmCensusNet

/- Compile a padded history query, inline earlier bit implementations and
   feed the resulting self-delimiting string to the current solver. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 1600
set_option linter.unusedSectionVars false

abbrev InputMask (l : ℕ) := Mat (width (wires l)) (space l)

structure Parts (l : ℕ) where
  checks : Trail (Small l) → Fin (arity l) → Net (2^l) 1
  hashes : Finset (Large l) → InputMask l → Net (arity l) (width (wires l))

structure Layer (l : ℕ) (R : Type) [Fintype R] (a : Oracle) (t : ℕ) where
  prev : Oracle
  macros : Macros
  M : ℕ
  A : ℕ
  m : ℕ
  ok : implements a prev macros (descCap (submitBound (wires l) (arity l) (2^l)
      (width (wires l)) M A)) m
  answer : StreamB → R → Bits (width (wires l))
  amp : Service a (wires l) (expandedCap (descCap (submitBound (wires l) (arity l) (2^l)
      (width (wires l)) M A)) m) t answer

variable {l t : ℕ} {R : Type} [Fintype R] {a : Oracle} (P : Layer l R a t)

def stage : StageImpl R a t :=
  ⟨wires l,P.prev,P.macros,_,P.m,P.ok,P.answer,P.amp⟩

def realizes (f : Ver l) (g : Parts l) :=
  (∀ h, Fits (2^l) (Fintype.card (Small l)) h → ∀ i, cost (g.checks h i) ≤ P.M ∧
    ∀ x, ev a P.prev (g.checks h i) x 0 = true ↔ batch (ordering l) (remaining f h) i x) ∧
  ∀ U : Finset (Large l), U.card = block l → ∀ A, cost (g.hashes U A) ≤ P.A ∧
    asBits a P.prev (g.hashes U A) = hashReport (space l) U A

def compiledAnswers (hl : 512 ≤ l) (g : Parts l) (ρ : R) : Responses l :=
  fun h c U A =>
    let C := submitNet (slots l hl) (g.checks h) c (g.hashes U A)
    P.answer (encodeNet (inlineCalls P.macros C)) ρ

theorem compiled_legal (hl : 512 ≤ l) (f : Ver l) (g : Parts l) (hh : realizes P f g)
    (ρ : R) (hgood : ¬violates (stage P) ρ) :
    legalFor l hl f (compiledAnswers P hl g ρ) := by
  intro h fit c U A hu
  have hc := hh.1 h fit
  obtain ⟨hm,he⟩ := hh.2 U hu A
  let C := submitNet (slots l hl) (g.checks h) c (g.hashes U A)
  have hc' : (encodeNet C).length ≤ (stage P).raw :=
    submit_description _ _ _ _ P.M P.A (fun i => (hc i).1) hm
  have hq : asBits a P.prev C =
      query (slots l hl) (batch (ordering l) (remaining f h)) c (hashReport (space l) U A) := by
    rw [← he]
    exact submit_exact _ _ _ _ _ _ _ (fun i => (hc i).2)
  rw [← hq]
  by_contra hn
  exact hgood ⟨C,hc',hn⟩

end
end Om
