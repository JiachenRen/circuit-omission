import OmPanel

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section
variable {R : Type} [Fintype R] {a : Oracle}

/- One engine for the entire instance. Tickets supply parameters at run
   time. A question carries no code and cannot select the engine. -/
structure Driver (l : ℕ) (R : Type) [Fintype R] (a : Oracle) (t : ℕ) where
  alphabet : Alphabet l
  φ : Ver l
  table : Responses l
  lo : List R → Layer (resize l) R a t
  hl : 2^512 ≤ l
  v : Fin 8 → R
  D : ℕ
  A : ℕ
  len : ℕ
  pc : Engine (len + guess l)
  param : {d : ℕ} → Ticket l d → Word len

variable (K : Driver l R a t) {X Y : Type} {d b : ℕ}

def under (i : Fin 7) := K.lo (priorCoins K.v i.succ)

def issued : Answers l :=
  fun {d} q => let i : Fin 7 := ⟨d,ticket_levels q⟩
               scriptedTest (under K i) K.pc K.hl (K.param q) (K.v i.succ)

def matchesPanel :=
  (∀ i : Fin 7, Within (under K i) K.pc (room l K.D K.A i.val)) ∧
  ∀ {d} (q : Ticket l d) w,
    execute a (under K ⟨d,ticket_levels q⟩).prev K.pc (Fin.append (K.param q) w) =
    bodyValue K.alphabet K.φ K.table (issued K) q w

def Done (p : Short (guess l) d X) (x : X) :=
  ∃ s, Metered K.lo K.hl K.v K.D K.A p x s

theorem done_ret (x : X) : Done K (.ret (d := d) x) x :=
  ⟨K.A,by rw [Metered]; exact ⟨rfl,rfl⟩⟩

theorem Done.seq {p : Short (guess l) d X} {q : X → Short (guess l) d Y} {x : X} {y : Y}
    (u : Done K p x) (v : Done K (q x) y) : Done K (.seq p q) y := by
  obtain ⟨m,h⟩ := u
  obtain ⟨n,g⟩ := v
  exact ⟨m+n+K.A,by rw [Metered]; exact ⟨x,m,n,h,g,rfl⟩⟩

theorem Done.map {p : Short (guess l) d X} {x : X}
    (u : Done K p x) (f : X → Y) : Done K (after p f) (f x) :=
  Done.seq K u (done_ret K (f x))

theorem Done.lift {p : Short (guess l) d X} {x : X}
    (u : Done K p x) : Done K (.up p) x := by
  obtain ⟨m,h⟩ := u
  exact ⟨m,by rw [Metered]; exact h⟩

theorem done_tab [Fintype X] {p : X → Short (guess l) d Y} {z : X → Y}
    (h : ∀ i, Done K (p i) (z i)) : Done K (.tab p) z := by
  unfold Done at h
  choose c hc using h
  exact ⟨K.A+∑ i, c i, by rw [Metered]; exact ⟨c,hc,rfl⟩⟩

/-- A rank parser selected by the finite instruction, with invalid
    strings rejected by the same engine. No input search in code generation. -/
theorem done_request (hk : matchesPanel K) [Fintype X] (q : Ticket l d)
    (rank : X ≃ Fin b) (size : b ≤ 2^guess l) (p : X → Short (guess l) d Bool)
    (g : X → Panel l d)
    (hdecode : ∀ w, unfoldTicket K.alphabet w q = orStop (guessRank rank w) g)
    (h : ∀ x, Done K (p x) (panelValue K.φ K.table (issued K) (g x))) :
    Done K (quantify p) (issued K q) := by
  let i : Fin 7 := ⟨d,ticket_levels q⟩
  have one (w : Word (guess l)) : Done K (readGuess rank p w)
      (execute a (under K i).prev K.pc (Fin.append (K.param q) w)) := by
    rw [hk.2 q w,bodyValue,hdecode,readGuess,orStop.eq_def]
    cases (guessRank rank w) with
    | none => exact done_ret K false
    | some x => exact h x
  unfold Done at one
  choose cost hc using one
  exact ⟨_,supply_rank K.lo K.hl K.v i rank size p K.pc (K.param q) (hk.1 i) cost hc⟩

theorem room_index (hl : 512 ≤ l) :
    (arity l + 1)*((Fintype.card (Large l)*Fintype.card (Large l))^(block l-1)*
      (Fintype.card (Large l)/3/2^(16*l)+1)) ≤ 2^guess l := by
  rw [large_size _ hl]
  exact index_fits hl

theorem room_point (hl : 512 ≤ l) (p : Patch l) :
    Fintype.card (Large l) ^ Fintype.card (Blk p.U) * (2^(16*l))^block l ≤ 2^guess l := by
  apply pair_fits _ Fintype.card_pos _ (enough_room l hl)
  · rw [large_size _ hl]
    exact (numeric_budget l hl).2.2.2.2.2.2.1
  · rw [Fintype.card_coe]; exact p.limit

theorem room_mask (hl : 512 ≤ l) : (2^space l)^width (wires l) ≤ 2^guess l := by
  have hw : width (wires l) ≤ space l := by
    rw [wires,width_eq _ (by omega)]
    exact (length_caps l hl).2.2.2.2
  exact matrix_fits (short_guesses _ hl _ _ hw le_rfl).2.1

end
end Om
