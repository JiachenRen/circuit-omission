import OmRaw

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- Check the direction of dependence even off promise. Changing
   current and future tables cannot change the decoder used to interpret
   an input to the current table. -/
variable (J : TableInput n l)
abbrev Roll (l : ℕ) := Fin 7 → Raw (resize l)

theorem stage_agreement (d : ℕ) {u v : Roll l} (h : ∀ i : Fin 7, i.val < d → u i = v i) :
    dispatchRaw { J with inner := u } d = dispatchRaw { J with inner := v } d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h' := ih fun i hi => h i (by omega)
    funext x j q
    simp only [dispatchRaw]
    split
    · rename_i eq
      rw [h ⟨j,ticket_levels q⟩ (by dsimp only; omega),h']
      rfl
    · rw [h']

theorem table_causal (d : ℕ) {u v : Roll l} (h : ∀ i : Fin 7, i.val < d → u i = v i) :
    adapter { J with inner := u } (dispatchRaw { J with inner := u } d) d =
      adapter { J with inner := v } (dispatchRaw { J with inner := v } d) d := by
  rw [stage_agreement J d h]; rfl

theorem some_raw (l : ℕ) (a b : Oracle) : ∃ T : Raw l, rawLaw a b T := by
  have hw : 2 ≤ width (wires l) := le_max_left _ _
  exact ⟨fun C => (legal_word hw (asBits a b C)).choose,fun C => (legal_word hw _).choose_spec⟩

def partialLaw (m : ℕ) (u : Roll l) :=
  ∀ i : Fin 7, i.val < m → rawLaw J.a
    (adapter { J with inner := u } (dispatchRaw { J with inner := u } i.val) i.val) (u i)

/-- Any sequence lawful so far can be extended without changing it.
    Choice here witnesses nonvacuity only. It is never called by the generator. -/
theorem extend_stack (d : ℕ) (u : Roll l) (hu : partialLaw J d u) :
    ∃ v, partialLaw J (d+1) v ∧ ∀ i : Fin 7, i.val < d → v i = u i := by
  obtain ⟨T,hT⟩ := some_raw (resize l) J.a
    (adapter { J with inner := u } (dispatchRaw { J with inner := u } d) d)
  let v : Roll l := fun i => if i.val = d then T else u i
  have same (i : Fin 7) (hi : i.val < d) : v i = u i := if_neg (ne_of_lt hi)
  refine ⟨v,?_,same⟩
  intro i hi
  rw [table_causal J i.val (u := v) (v := u) (fun j h => same j (by omega))]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|h
  · rw [same i h]; exact hu i h
  · rw [h,show v i = T from if_pos h]; exact hT

theorem legal_extension (ok : rawLaw J.a J.a J.outer) :
    ∃ v, legalStack { J with inner := v } := by
  have step (d : ℕ) : ∃ v, partialLaw J d v := by
    induction d with
    | zero => exact ⟨J.inner,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ d ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv,_⟩ := extend_stack J d u hu
      exact ⟨v,hv⟩
  obtain ⟨v,hv⟩ := step 7
  exact ⟨v,ok,fun i => hv i i.isLt⟩

end
end Om
