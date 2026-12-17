import OmWidth
import OmCausal

/- The parameter printer does not depend on a tape, a guess or the
   field implementation. Its input is the data word from packQuery. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 2000
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}

def asWritten : Macros := fun k => .ask k

theorem no_change {m : ℕ} (G : Net n m) : inlineCalls asWritten G = G := by
  induction G with
  | serial _ _ h k | pair _ _ h k => rw [inlineCalls,h,k]
  | _ => rfl

def recipeAt (e r l : ℕ) :=
  (Prints.shortPlan (e := e) asWritten l (panelCPU (e+guess l) r)).plan

def tapeAt (e r l : ℕ) := Writer.script (recipeAt e r l)

def packetWidth (n l : ℕ) :=
  let s := 2^(5*l+6)
  let q := 2^(80*l)
  let b := s*s
  let p := s+1+s*b
  let g := guess l
  n+1+n + (p+((arity l+1)+(q+(g+(b+(b+((space l+1)+(g+(g+3)))))))))

def readsAt (l : ℕ) :=
  let q := 2^(80*l)
  width (wires l) + (1 + (2*(space l+1) + q*(q*((space l+1)+1))))

/-- Executable generator on the serialized parameter input. No field,
    engine, table, guessed word or solution is supplied to this program. -/
def generateScript (n l : ℕ) := tapeAt (packetWidth n l) (readsAt l) l

def generate (n l : ℕ) (z : StreamB) : StreamB :=
  let p := generateScript n l
  Writer.output p z (2*p.length)

noncomputable section
def fixedRecipe (n l : ℕ) := (Prints.shortPlan asWritten l (verifierCPU n l)).plan
def verifierTape (n l : ℕ) := Writer.script (fixedRecipe n l)

def emitVerifier (n l : ℕ) (z : Word (envSize n l)) :=
  Writer.output (verifierTape n l) (Writer.tape z) (writerClock (envSize n l) (chipLength n l))

theorem script_shape (n : ℕ) (hl : 512 ≤ l) :
    generateScript n l = verifierTape n l := by
  have hp : packetWidth n l = envSize n l := by
    simp only [envSize,packetBits,pastBits,Board,Cell,Fintype.card_prod,
      small_size,large_size _ hl,packetWidth]
  have hr : readsAt l = laneCount l := by
    simp only [laneCount,Socket,Degree,Pick,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_option,Fintype.card_unit,Fintype.card_fin,large_size _ hl,readsAt]
  rw [generateScript,hp,hr]
  rfl

theorem actual_bytes (n l : ℕ) (z : Word (envSize n l)) :
    putBits z (fixedRecipe n l) = encodeNet
      (buildShort l (specialize (verifierCPU n l) z)) := by
  rw [fixedRecipe,Prints.exactBytes,no_change]

theorem recipe_bound (n l : ℕ) :
    (fixedRecipe n l).length ≤ chipLength n l := by
  let x : Word (envSize n l) := fun _ => false
  rw [← put_length x,actual_bytes]
  have h : cost (buildShort l (specialize (verifierCPU n l) x)) ≤ chipBudget n l :=
    short_clock_size l (specialize (verifierCPU n l) x)
  exact (sizeB _).1.trans (cap_up h)

theorem tape_clock (n l : ℕ) :
    2*(verifierTape n l).length ≤ writerClock (envSize n l) (chipLength n l) :=
  Nat.mul_le_mul_left 2 ((Writer.length_bound _).trans
    (Nat.mul_le_mul_right _ (recipe_bound n l)))

theorem fixed_emit (n l : ℕ) (z : Word (envSize n l)) :
    emitVerifier n l z = encodeNet (buildShort l (specialize (verifierCPU n l) z)) :=
  (Writer.output_ok _ _ _ (tape_clock n l)).trans (actual_bytes n l z)

theorem uniform_emit (α : Alphabet l) (hl : 512 ≤ l) (x : Boundary n)
    {d : ℕ} (q : Ticket l d) :
    emitVerifier n l (packQuery α hl x q) = encodeNet (verifierNet α hl x q) :=
  fixed_emit ..

theorem generate_exact (α : Alphabet l) (hl : 512 ≤ l) (x : Boundary n)
    {d : ℕ} (q : Ticket l d) :
    generate n l (List.ofFn (packQuery α hl x q)) = encodeNet (verifierNet α hl x q) := by
  rw [generate,script_shape n hl]
  exact (Writer.output_ok _ _ _ le_rfl).trans (actual_bytes n l (packQuery α hl x q))

theorem emission_poly {L N : ℕ → ℕ} (hl : ∀ i, 512 ≤ L i)
    (hn : Poly (fun i => 2^L i)) (hs : Poly N) :
    Poly (fun i => writerClock (envSize (N i) (L i)) (chipLength (N i) (L i))) := by
  have e : Poly (fun i => envSize (N i) (L i)) :=
    Poly.plus (Poly.plus (Poly.plus hs (Poly.const 1)) hs) (record_bounds hl hn).1
  exact poly_writer _ _ e (description_poly hl hn hs)

theorem generation_clock {L N : ℕ → ℕ} (hl : ∀ i, 512 ≤ L i)
    (hn : Poly (fun i => 2^L i)) (hs : Poly N) :
    Poly (fun i => 2*(generateScript (N i) (L i)).length) := by
  apply Poly.bound _ (emission_poly hl hn hs)
  intro i
  rw [script_shape _ (hl i)]
  exact tape_clock ..

end
end Om
