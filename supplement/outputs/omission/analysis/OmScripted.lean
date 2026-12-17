import OmCharges

/- At the smaller scale use the two-tape writer, including on a call
   selected by earlier replies. A malformed history returns zeros.
   Legal answers are required only at histories within the search bound. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
noncomputable section
variable {R : Type} [Fintype R] {a : Oracle}
variable (L : Layer l R a t) {C : Word e → Net (2^l) 1} (p : Prints L.macros C)
  (hl : 512 ≤ l)

def streamReplies (L : Layer l R a t) (p : Prints L.macros C) (hl : 512 ≤ l) (x : Word e) (r : R) : Responses l :=
  fun h c U D =>
    if Fits (2^l) (Fintype.card (Small l)) h then
      let w := Writer.script (p.queryPlan hl h c U D).plan
      L.answer (Writer.output w (Writer.tape x) (writerClock e (serviceLength L))) r
    else 0

theorem streamed_legal (hb : ∀ x, capacity L (cost (C x)))
    (x : Word e) (r : R) (hg : ¬violates (stage L) r) :
    legalFor l hl (fun z => ev a L.prev (C x) z 0) (streamReplies L p hl x r) := by
  intro h hf c U D hu
  have hr := build_ok L hl _ (hb x) _ (C x) le_rfl (fun _ => rfl)
  rw [streamReplies,if_pos hf]
  rw [(query_bits L p hl h c U D hb hf x r).2]
  exact compiled_legal L hl _ _ hr r hg h hf c U D hu

variable (M : Layer (resize l) R a t) (q : Engine (e + guess l)) (ht : 2^512 ≤ l)

def scriptedBody (M : Layer (resize l) R a t) (q : Engine (e + guess l)) (ht : 2^512 ≤ l) (x : Word e) (r : R) :=
  let v := fun z => ev a M.prev (buildShort l (specialize q x)) z 0
  let answers := streamReplies M (Prints.shortPlan M.macros l q) (inner_scale l ht) x r
  program (resize l) v answers

def scriptedTest (M : Layer (resize l) R a t) (q : Engine (e + guess l)) (ht : 2^512 ≤ l) (x : Word e) (r : R) :=
  interp (brute _) (scriptedBody M q ht x r)

theorem scripted_iff (x : Word e) (r : R) (hg : ¬violates (stage M) r)
    (hc : capacity M (clockCost l q.width q.ticks)) :
    scriptedTest M q ht x r = true ↔
      ∃ w, execute a M.prev q (Fin.append x w) = true := by
  have hs := inner_scale l ht
  have h := streamed_legal M (Prints.shortPlan M.macros l q) hs
    (specialization_capacity M q hc) x r hg
  rw [scriptedTest,scriptedBody]
  rw [program_eq _ hs _ (brute_exact _ _), history_decides _ hs _ _ h]
  simp only [short_clock_exact l (specialize q x) a M.prev
    (execute a M.prev (specialize q x)) (fun _ => rfl)]
  rw [padShort,trial_exact]
  simp [agrees,specialize_ok]

/-- The script clock used for a question depends on driver widths, never
    on the answers returned. This includes every word and every mask. -/
theorem writer_ready (x : Word e) (r : R)
    (hc : capacity M (clockCost l q.width q.ticks)) (h : Trail (Small (resize l)))
    (c : ℕ) (U : Finset (Large (resize l))) (D : InputMask (resize l))
    (hf : Fits (2^resize l) (Fintype.card (Small (resize l))) h) :
    let p := Prints.shortPlan M.macros l q
    let w := Writer.script (p.queryPlan (inner_scale l ht) h c U D).plan
    let d := writerClock e (serviceLength M)
    2*w.length ≤ d ∧
    M.answer (Writer.output w (Writer.tape x) d) r =
      compiledAnswers M (inner_scale l ht) (instanceNet _ (buildShort l (specialize q x))) r h c U D :=
  query_bits M (Prints.shortPlan M.macros l q) (inner_scale l ht) h c U D
    (specialization_capacity M q hc) hf x r

theorem smaller_charge (x : Word e) (r : R) (α d : ℕ) (y : Bool)
    (h : Charged α (fun _ z => 2^guess (resize l)*z) (scriptedBody M q ht x r) y d) :
    d ≤ innerWork l * α :=
  bottom_time _ _ _ _ h


end
end Om
