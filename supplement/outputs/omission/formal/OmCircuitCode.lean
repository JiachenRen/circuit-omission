import OmQuantum
import Mathlib.Computability.Primrec

/- An explicit finite description of an entire query circuit. The code
   for each gate lists its action on basis labels. This is for effective
   enumeration only, with no polynomial claim on expanded table size. -/
namespace Om
open ListSearch Encodable
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1800
variable {d : ℕ}
local instance vecCode {T : Type} [Encodable T] {d : ℕ} : Encodable (Fin d → T) :=
  ofEquiv (Mathlib.Vector T d) (Equiv.vectorEquivFin T d).symm
local instance descCode : Encodable Description :=
  ofLeftInjection (fun c => encodeNet c.net) readD readD_ok

abbrev Routes (d : ℕ) := (Fin d → Fin d) × (Fin d → Fin d)

def readPerm (p : Routes d) : Option (Equiv.Perm (Fin d)) :=
  if h : (∀ i, p.2 (p.1 i) = i) ∧ (∀ i, p.1 (p.2 i) = i) then
    some ⟨p.1,p.2,h.1,h.2⟩ else none

local instance permCode : Encodable (Equiv.Perm (Fin d)) :=
  ofLeftInjection (fun p => ((p : Fin d → Fin d),(p.symm : Fin d → Fin d))) readPerm (by
    intro p
    unfold readPerm
    rw [dif_pos (by simp)]
    exact congrArg some (Equiv.ext fun _ => rfl))

def readPort (p : (Fin d → Address) × Equiv.Perm (Fin d)) : Option (BitPort (Fin d) Address) :=
  if h : (∀ i, p.1 (p.2 i) = p.1 i) ∧ (∀ i, p.2 (p.2 i) = i) then
    some ⟨p.1,p.2,h.1,h.2⟩ else none

local instance portCode : Encodable (BitPort (Fin d) Address) :=
  ofLeftInjection (fun p => (p.addr,p.flip)) readPort (by
    intro p
    rw [readPort,dif_pos ⟨p.same,p.twice⟩])

def readMix (p : Equiv.Perm (Fin d) × (Fin d → Bool)) : Option (Pairing (Fin d)) :=
  if h : (∀ i, p.1 (p.1 i) = i) ∧ (∀ i, p.2 (p.1 i) = !(p.2 i)) then
    some ⟨p.1,h.1,p.2,h.2⟩ else none

local instance mixCode : Encodable (Pairing (Fin d)) :=
  ofLeftInjection (fun p => (p.swap,p.right)) readMix (by
    intro p
    rw [readMix,dif_pos ⟨p.twice,p.other⟩])

local instance gateCode : Encodable (RealGate (Fin d)) :=
  ofLeftInverse (α := Equiv.Perm (Fin d) ⊕ Pairing (Fin d))
    (fun g => match g with | .rev p => .inl p | .mix p => .inr p)
    (Sum.elim RealGate.rev RealGate.mix) (by intro g; cases g <;> rfl)

abbrev FormatQ := Σ d, Fin d × List (Instruction (Fin d)) × (Fin d → Bool)

def formatQ (p : CircuitQ) : FormatQ :=
  ⟨p.d,p.input,p.program,fun i => decide (i ∈ p.accept)⟩

def fromFormat (z : FormatQ) : CircuitQ :=
  ⟨z.1,z.2.1,z.2.2.1,Finset.univ.filter fun i => z.2.2.2 i = true⟩

theorem format_back (p : CircuitQ) : fromFormat (formatQ p) = p := by
  have h : (Finset.univ.filter fun i => decide (i ∈ p.accept) = true) = p.accept := by ext; simp
  simp only [fromFormat,formatQ,h]

def circuitNumber (p : CircuitQ) := encode (formatQ p)

def readCircuit (u : ℕ) : CircuitQ := ((Encodable.decode u : Option FormatQ).map fromFormat).getD rejectQ

theorem circuit_back (p : CircuitQ) : readCircuit (circuitNumber p) = p := by
  simp [readCircuit,circuitNumber,encodek,format_back]

end
end Om
