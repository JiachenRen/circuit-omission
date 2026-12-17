import OmDriver

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2400
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- Common source proof. A run records data and instructions alone.
   Erasure to the finite search has no assumption about bit costs.
   The metered interpretation is a separate theorem. -/
structure SourceRun (l : ℕ) where
  alphabet : Alphabet l
  hl : 2^512 ≤ l
  φ : Ver l
  table : Responses l
  issue : Answers l

variable (K : SourceRun l) {X Y : Type} {d b : ℕ}

inductive Evaluated (K : SourceRun l) :
    {d : ℕ} → {X : Type} → Short (guess l) d X → X → Prop
  | emit {d X} (x : X) : Evaluated K (.ret (d := d) x) x
  | next {d X Y} {p : Short (guess l) d X} {q : X → Short (guess l) d Y} {x y} :
      Evaluated K p x → Evaluated K (q x) y → Evaluated K (.seq p q) y
  | raise {d X} {p : Short (guess l) d X} {x} :
      Evaluated K p x → Evaluated K (.up p) x
  | rows {d X Y} [Fintype X] {p : X → Short (guess l) d Y} {z : X → Y} :
      (∀ i, Evaluated K (p i) (z i)) → Evaluated K (.tab p) z
  | send {d b X} [Fintype X] (q : Ticket l d) (rank : X ≃ Fin b) (size : b ≤ 2^guess l)
      (p : X → Short (guess l) d Bool) (g : X → Panel l d)
      (hdecode : ∀ w, unfoldTicket K.alphabet w q = orStop (guessRank rank w) g)
      (h : ∀ x, Evaluated K (p x) (panelValue K.φ K.table K.issue (g x))) :
      Evaluated K (quantify p) (K.issue q)

theorem Evaluated.map {p : Short (guess l) d X} {x : X}
    (u : Evaluated K p x) (f : X → Y) : Evaluated K (after p f) (f x) :=
  .next u (.emit (f x))

def solvesTickets :=
  ∀ {d} (q : Ticket l d), K.issue q = true ↔
    ∃ w, bodyValue K.alphabet K.φ K.table K.issue q w = true

theorem source_exact (hs : solvesTickets K) {p : Short (guess l) d X} {y : X}
    (evd : Evaluated K p y) : y = interp (brute _) p := by
  induction evd with
  | emit => rw [interp]
  | next _ _ ih jh => rw [interp,← ih]; exact jh
  | raise _ ih => rw [interp]; exact ih
  | rows _ ih => rw [interp]; exact funext ih
  | @send d b X inst q rank size p g hd _ ih =>
    apply Bool.eq_iff_iff.mpr
    have hx : Fintype.card X ≤ 2^guess l := by rw [Fintype.card_congr rank,Fintype.card_fin]; exact size
    rw [hs q,quantify_iff (brute_exact _ _) p hx]
    constructor
    · rintro ⟨w,h⟩
      rw [bodyValue,hd,orStop.eq_def] at h
      cases h' : guessRank rank w with
      | none => rw [h'] at h; contradiction
      | some x =>
        rw [h'] at h
        exact ⟨x,(ih x).symm.trans h⟩
    · rintro ⟨x,h⟩
      refine ⟨(rankWord _).symm (Fin.castLE size (rank x)),?_⟩
      rw [bodyValue,hd,rank_lengths]
      exact (ih x).trans h

variable {R : Type} [Fintype R] {a : Oracle}

def sourceOf (V : Driver l R a t) : SourceRun l :=
  ⟨V.alphabet,V.hl,V.φ,V.table,issued V⟩

theorem as_metered (V : Driver l R a t) (hk : matchesPanel V)
    {p : Short (guess l) d X} {y : X} (evd : Evaluated (sourceOf V) p y) : Done V p y := by
  induction evd with
  | emit => exact done_ret V _
  | next _ _ ih jh => exact Done.seq V ih jh
  | raise _ ih => exact Done.lift V ih
  | rows _ ih => exact done_tab V ih
  | send q rank size p g hd _ ih => exact done_request V hk q rank size p g hd ih

end
end Om
