import OmSpecialize

/- A compositional printer for every padded census call with a
   parameterized verifier. This is the literal description after all
   earlier bit implementations have been substituted. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 480000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
section
namespace Prints
variable {S : Macros} {F : Word e → Net n 1} {r : ℕ}

def trialCode (p : Prints S F) (hn : n ≤ r) (k : ℕ) (y : Word n) :
    Prints S (fun x => trialNet hn (F x) k y) :=
  ((fixed S (.wires (Fin.castLE hn))).seq p).conj
    (fixed S (everyNet (demand hn k y) (List.finRange n)))

def each {I : Type} (A : Word e → I → Net n 1) (u : ∀ i, Prints S (fun x => A x i)) :
    (h : List I) → Prints S (fun x => everyNet (A x) h)
  | [] => fixed S (.constant (fun _ => true))
  | i::h => (u i).conj (each A u h)

variable (L : Slot j n ↪ Fin r) (A : Word e → Fin j → Net n 1)
    (h : ∀ i, Prints S (fun x => A x i))

def marked (h : ∀ i, Prints S (fun x => A x i)) (i : Fin j) :
    Prints S (fun x => requireFlag L (A x) i) :=
  (fixed S (col (L (i,none)))).switch
    ((fixed S (.wires (fun t => L (i,some t)))).seq (h i))
    (fixed S (.constant (fun _ => true)))

def accept (h : ∀ i, Prints S (fun x => A x i)) (c : ℕ) :
    Prints S (fun x => acceptNet L (A x) c) :=
  (fixed S (tallyTest (fun i => L (i,none)) c)).conj
    ((each (fun x => requireFlag L (A x)) (marked L A h) (List.finRange j)).conj
      (fixed S (everyNet (zeros L) (List.finRange r))))

def submit (h : ∀ i, Prints S (fun x => A x i)) (c : ℕ) (H : Net j k) :
    Prints S (fun x => submitNet L (A x) c H) :=
  many k (fun x i => switchBit (acceptNet L (A x) c)
    (.serial (.wires (fun z => L (z,none))) (.serial H (col i))) (.constant (fun _ => false)))
    (fun i => (accept L A h c).switch
      (fixed S (.serial (.wires (fun z => L (z,none))) (.serial H (col i))))
      (fixed S (.constant (fun _ => false))))

noncomputable section
variable {G : Type} [Field G] [Fintype G] [Module (ZMod 2) G]

def check (p : Prints S F) (ord : Fin j ≃ Labels G n) (d : ℕ)
    (t : Trail G) (i : Fin j) :
    Prints S (fun x => checkNet ord d (F x) t i) :=
  (p.conj (fixed S (everyNet (hitNet n d) t))).conj
    (fixed S (andNet (cellNet n d (ord i).1) (optional n (ord i).2)))

def queryPlan {C : Word e → Net (2^l) 1} (p : Prints S C)
    (hl : 512 ≤ l) (h : Trail (Small l)) (c : ℕ) (U : Finset (Large l)) (D : InputMask l) :
    Prints S (fun x => submitNet (slots l hl) ((instanceNet l (C x)).checks h) c
      ((instanceNet l (C x)).hashes U D)) :=
  submit (slots l hl) (fun x => (instanceNet l (C x)).checks h)
    (p.check (ordering l) (5*l+6) h) c (hashNet (arity l) U D)

def shortPlan (S : Macros) (l : ℕ) (p : Engine (e + guess l)) :
    Prints S (fun x : Word e => buildShort l (specialize p x)) :=
  (run S p).trialCode (shrink_once l) 0 (fun _ => false)

end
end Prints
end

noncomputable section
variable {R : Type} [Fintype R] {a : Oracle} (L : Layer l R a t)
  {C : Word e → Net (2^l) 1} (p : Prints L.macros C)
  (hl : 512 ≤ l) (h : Trail (Small l)) (c : ℕ) (U : Finset (Large l)) (D : InputMask l)

def emitAnswer (u : PrintPlan e) (x : Word e) (r : R) :=
  L.answer (List.ofFn (ev a L.prev (wirePrinter u) x)) r

theorem emitted_reply (x : Word e) (r : R) :
    emitAnswer L (p.queryPlan hl h c U D).plan x r =
      compiledAnswers L hl (instanceNet l (C x)) r h c U D := by
  rw [emitAnswer,printer_ok,Prints.exactBytes]
  rfl

def serviceLength := expandedCap (descCap (submitBound (wires l) (arity l) (2^l)
    (width (wires l)) L.M L.A)) L.m

theorem emitted_length (hb : ∀ x, capacity L (cost (C x)))
    (hf : Fits (2^l) (Fintype.card (Small l)) h) :
    (p.queryPlan hl h c U D).plan.length ≤ serviceLength L := by
  let x : Word e := fun _ => false
  rw [← put_length x,Prints.exactBytes]
  apply (raw_iff ..).mp
  apply expanded_in
  · apply submit_description _ _ _ _ L.M L.A
    · intro i
      exact (check_cost _ _ _ h i hf le_rfl).trans (by rw [small_size]; exact (hb x).1)
    · exact (lin_cost _).trans (hb x).2
  · exact fun i hi => (L.ok i hi).2.1

theorem emitted_cost (hb : ∀ x, capacity L (cost (C x)))
    (hf : Fits (2^l) (Fintype.card (Small l)) h) :
    cost (wirePrinter (p.queryPlan hl h c U D).plan) ≤
      e+1 + serviceLength L * (e+3) :=
  (printer_cost _).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (emitted_length L p hl h c U D hb hf)) _)

theorem specialization_capacity {a : Oracle} (M : Layer (resize l) R a t)
    (q : Engine (e + guess l)) (hb : capacity M (clockCost l q.width q.ticks))
    (x : Word e) : capacity M (cost (buildShort l (specialize q x))) :=
  capacity_le hb (short_clock_size l (specialize q x))


end
end Om
