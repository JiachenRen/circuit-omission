import OmCensusEmit

/- A bitwise implementation of a parameterized description. One plan
   symbol is consumed per forward transition. A seek moves at most one
   square of the parameter tape. A rewind never reads the next instruction.
   The output tape is stored with its most recently written bit first. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 460000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
section
namespace Writer

inductive Mode where
  | tag | literal | seek | back
  deriving DecidableEq, Repr

structure State where
  mode : Mode
  source : StreamB
  left : StreamB
  right : StreamB
  out : StreamB
  deriving Repr

def start (p x : StreamB) : State := ⟨.tag,p,[],x,[]⟩

def step : State → State
  | ⟨.back,p,[],x,o⟩ => ⟨.tag,p,[],x,o⟩
  | ⟨.back,p,b::l,x,o⟩ => ⟨.back,p,l,b::x,o⟩
  | ⟨.tag,b::p,l,x,o⟩ => ⟨if b then .seek else .literal,p,l,x,o⟩
  | ⟨.literal,b::p,l,x,o⟩ => ⟨.tag,p,l,x,b::o⟩
  | ⟨.seek,true::p,l,b::x,o⟩ => ⟨.seek,p,b::l,x,o⟩
  | ⟨.seek,false::p,l,b::x,o⟩ => ⟨.back,p,l,b::x,b::o⟩
  | s => s

def put : Initial e → StreamB
  | .num b => [false,b]
  | .copy i => true::unary i.val

def script : PrintPlan e → StreamB
  | [] => []
  | i::t => put i ++ script t

theorem length_bound (u : PrintPlan e) : (script u).length ≤ u.length*(e+2) := by
  induction u with
  | nil => simp [script]
  | cons i u ih =>
    rw [script,List.length_append,List.length_cons,Nat.succ_mul,add_comm (u.length*_)]
    apply Nat.add_le_add _ ih
    cases i <;> simp [put,unary]

/-- The potential counts a forward scan plus every possible return,
    even on truncated instructions or addresses outside the word. -/
def budget (s : State) := 2 * s.source.length + s.left.length +
  if s.mode = .back then 1 else 0

theorem progress (s : State) : step s = s ∨ budget (step s) < budget s := by
  obtain ⟨m,p,l,x,o⟩ := s
  cases m with
  | back => cases l <;> right <;> simp [step,budget]
  | tag =>
    cases p with
    | nil => exact .inl rfl
    | cons b p => cases b <;> right <;> simp [step,budget]
  | literal => cases p <;> simp [step,budget]
  | seek =>
    cases p with
    | nil => exact .inl rfl
    | cons b p => cases b <;> cases x <;> simp [step,budget] <;> omega

theorem rests (s : State) (d : ℕ) (h : budget s ≤ d) :
    step (step^[d] s) = step^[d] s := by
  induction d generalizing s with
  | zero =>
    rcases progress s with he|h'
    · exact he
    · omega
  | succ d ih =>
    rcases progress s with he|h'
    · rw [Function.iterate_fixed he,he]
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem reset (p l x o : StreamB) :
    step^[l.length+1] ⟨.back,p,l,x,o⟩ = ⟨.tag,p,[],l.reverse ++ x,o⟩ := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons,Function.iterate_succ_apply,step,ih]
    simp

theorem seek (p l x o : StreamB) (i : Fin x.length) :
    step^[i.val+1+(i.val+l.length+1)] ⟨.seek,unary i.val ++ p,l,x,o⟩ =
      ⟨.tag,p,[],l.reverse ++ x,x.get i::o⟩ := by
  induction x generalizing l with
  | nil => exact Fin.elim0 i
  | cons b x ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,zero_add]
      rw [add_comm 1,Function.iterate_add_apply]
      exact reset p l (b::x) (b::o)
    · rw [Fin.val_succ,show (j.val+1+1+(j.val+1+l.length+1)) =
        (j.val+1+(j.val+(b::l).length+1))+1 by simp; omega,
        Function.iterate_succ_apply]
      change step^[_] ⟨.seek,unary j.val ++ p,b::l,x,o⟩ = _
      rw [ih]
      simp



def tape (x : Word e) := List.ofFn x

theorem one (p o : StreamB) (x : Word e) (i : Initial e) :
    ∃ d ≤ 2*(put i).length,
      step^[d] ⟨.tag,put i ++ p,[],tape x,o⟩ = ⟨.tag,p,[],tape x,initValue x i::o⟩ := by
  cases i with
  | num b => exact ⟨2,by simp [put],rfl⟩
  | copy j =>
    let u : Fin (tape x).length := Fin.cast (by simp [tape]) j
    have hu : (tape x).get u = x j := by simp [u,tape]
    refine ⟨(u.val+1+(u.val+([] : StreamB).length+1))+1,?_,?_⟩
    · simp [u,put,unary]; omega
    rw [Function.iterate_succ_apply]
    simpa only [hu,List.reverse_nil,List.nil_append] using (seek p [] (tape x) o u)

theorem scan (u : PrintPlan e) (x : Word e) (o : StreamB) :
    ∃ d ≤ 2*(script u).length, step^[d] ⟨.tag,script u,[],tape x,o⟩ =
      ⟨.tag,[],[],tape x,(putBits x u).reverse ++ o⟩ := by
  induction u generalizing o with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | cons i t ih =>
    obtain ⟨d,hd,h1⟩ := one (script t) o x i
    obtain ⟨d',hd',h2⟩ := ih (initValue x i::o)
    refine ⟨d'+d,?_,?_⟩
    · rw [script,List.length_append]; omega
    rw [script,Function.iterate_add_apply,h1,h2]
    simp [putBits]

def output (p x : StreamB) (d : ℕ) := (step^[d] (start p x)).out.reverse

theorem output_ok (u : PrintPlan e) (x : Word e) (d : ℕ)
    (hd : 2*(script u).length ≤ d) :
    output (script u) (tape x) d = putBits x u := by
  obtain ⟨k,hk,h⟩ := scan u x []
  let z : State := ⟨.tag,[],[],tape x,(putBits x u).reverse ++ []⟩
  have done : step z = z := rfl
  rw [output,show d = d-k+k by omega,Function.iterate_add_apply,start,h]
  rw [Function.iterate_fixed done]
  simp [z]

theorem every_source (p x : StreamB) :
    step (step^[2*p.length] (start p x)) = step^[2*p.length] (start p x) :=
  rests _ _ (by simp [budget,start])

end Writer

noncomputable section
variable {R : Type} [Fintype R] {a : Oracle}
def writerClock (e V : ℕ) := 2*(V*(e+2))

theorem poly_writer (u v : ℕ → ℕ) (hu : Poly u) (hv : Poly v) :
    Poly (fun i => writerClock (u i) (v i)) :=
  Poly.times (Poly.const 2) (Poly.times hv (Poly.plus hu (Poly.const 2)))

theorem query_bits (L : Layer l R a t) {C : Word e → Net (2^l) 1}
    (p : Prints L.macros C) (hl : 512 ≤ l) (h : Trail (Small l)) (c : ℕ)
    (U : Finset (Large l)) (D : InputMask l) (hb : ∀ x, capacity L (cost (C x)))
    (hf : Fits (2^l) (Fintype.card (Small l)) h) (x : Word e) (r : R) :
    let w := Writer.script (p.queryPlan hl h c U D).plan
    let d := writerClock e (serviceLength L)
    2*w.length ≤ d ∧
    L.answer (Writer.output w (Writer.tape x) d) r =
      compiledAnswers L hl (instanceNet l (C x)) r h c U D := by
  have cap := emitted_length L p hl h c U D hb hf
  have hw := Nat.mul_le_mul_left 2 ((Writer.length_bound _).trans (Nat.mul_le_mul_right _ cap))
  refine ⟨hw,?_⟩
  rw [Writer.output_ok _ x (writerClock e (serviceLength L)) hw,Prints.exactBytes]
  rfl

end

end
end Om
