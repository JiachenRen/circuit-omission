import OmEight

/- A reduction only needs implementations for the predicates which reach
   a question node. In particular one must not assume bounded circuits
   for every function on a short witness. -/
namespace Om
open ListSearch
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1500
variable {b l : ℕ}

abbrev DomainS (b : ℕ) := ℕ → (Word b → Bool) → Prop

def stays (S : Dispatch b) (D : DomainS b) : {d : ℕ} → {X : Type} → Short b d X → Prop
  | _,_,.ret _ => True
  | _,_,.seq p q => stays S D p ∧ stays S D (q (interp S p))
  | _,_,@Short.tab _ _ _ _ _ p => ∀ i, stays S D (p i)
  | _,_,.up p => stays S D p
  | d+1,_,.question p => (∀ w, stays S D (p w)) ∧ D d (fun w => interp S (p w))

theorem stays_eq (S T : Dispatch b) (D : DomainS b) {d X}
    (p : Short b d X) (h : stays S D p)
    (he : ∀ i, i < d → ∀ q, D i q → S i q = T i q) : interp S p = interp T p := by
  induction p with
  | ret x => rw [interp,interp]
  | seq p q ih jh =>
    rw [stays] at h
    rw [interp,interp,← ih h.1 he]
    exact jh _ h.2 he
  | tab p ih =>
    rw [stays] at h
    rw [interp,interp]
    exact funext fun i => ih i (h i) he
  | up p ih =>
    rw [stays] at h
    rw [interp,interp]
    exact ih h (fun _ hi => he _ (by omega))
  | @question d p ih =>
    rw [stays] at h
    have ee : (fun w => interp S (p w)) = (fun w => interp T (p w)) :=
      funext fun w => ih w (h.1 w) (fun _ hi => he _ (by omega))
    rw [interp,interp,he d (by omega) _ h.2,ee]

def padShort (l : ℕ) (p : Word (guess l) → Bool) :=
  trial (shrink_once l) p 0 (fun _ => false)

def onlyInvoked (l : ℕ) (D : Fin 7 → Ver (resize l) → Prop) : DomainS (guess l) :=
  fun i p => ∀ hi : i < 7, D ⟨i,hi⟩ (padShort l p)

theorem on_domain (hl : 2^512 ≤ l) (E : Inner l) (D : Fin 7 → Ver (resize l) → Prop)
    (he : ∀ i v, D i v → legalFor (resize l) (inner_scale l hl) v (E i v))
    (i : ℕ) (hi : i < 7) (p : Word (guess l) → Bool) (hp : onlyInvoked l D i p) :
    brute _ i p = plug l E i p := by
  have hs := inner_scale l hl
  apply Bool.eq_iff_iff.mpr
  rw [brute_exact _ 7 i hi,plug,dif_pos hi]
  change _ ↔ interp (brute _) (program (resize l) (padShort l p) (E ⟨i,hi⟩ (padShort l p))) = true
  rw [program_eq _ hs _ (brute_exact _ _),history_decides _ hs _ _ (he _ _ (hp hi))]
  rw [padShort,trial_exact]
  simp [agrees]

theorem reached_exact (hl : 2^512 ≤ l) (f : Ver l) (e : Responses l) (E : Inner l)
    (D : Fin 7 → Ver (resize l) → Prop)
    (ho : ∀ h, legalFor l h f e)
    (reach : stays (brute _) (onlyInvoked l D) (program l f e))
    (he : ∀ i v, D i v → legalFor (resize l) (inner_scale l hl) v (E i v)) :
    nested l f e E = true ↔ ∃ x, f x = true := by
  have hs : 512 ≤ l := (by norm_num : 512 ≤ 2^512).trans hl
  rw [nested,if_pos hl,← stays_eq _ _ _ _ reach (on_domain hl E D he),
    program_eq _ hs _ (brute_exact _ _),history_decides _ hs _ _ (ho hs)]

end
end Om
