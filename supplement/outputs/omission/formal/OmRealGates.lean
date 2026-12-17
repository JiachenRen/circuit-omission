import OmEffective

/- A universal real gate convention. A paired Hadamard is multiplied by
   a global phase so that its entries are Gaussian dyadics. A single
   scalar shared by all paths drops out of the final probability. -/
namespace Om
open Finset Complex
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1450
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I]

structure Pairing (I : Type) where
  swap : I ≃ I
  twice : ∀ i, swap (swap i) = i
  right : I → Bool
  other : ∀ i, right (swap i) = !(right i)

inductive RealGate (I : Type) where
  | rev (p : I ≃ I)
  | mix (p : Pairing I)

noncomputable def factorH : ℂ := ⟨1/2,1/2⟩

theorem factor_sq : normSq factorH = 1/2 := by
  rw [normSq_apply]
  dsimp [factorH]
  norm_num

noncomputable def mixStep (p : Pairing I) (x : I → ℂ) (i : I) :=
  factorH * (if p.right i then x (p.swap i) - x i else x i + x (p.swap i))

noncomputable def actionQ : RealGate I → (I → ℂ) → I → ℂ
  | .rev p,x => x ∘ p
  | .mix p,x => mixStep p x

theorem pair_mass (p : Pairing I) (x : I → ℂ) (i : I) :
    normSq (mixStep p x i) + normSq (mixStep p x (p.swap i)) =
    normSq (x i) + normSq (x (p.swap i)) := by
  simp only [mixStep,p.other,p.twice,map_mul,factor_sq]
  cases p.right i <;> simp [normSq_apply] <;> ring

theorem mass_preserved (p : RealGate I) (x : I → ℂ) :
    mass (actionQ p x) = mass x := by
  cases p with
  | rev σ => exact Fintype.sum_equiv σ _ _ (fun _ => rfl)
  | mix h =>
    have he (z : I → ℂ) : (∑ i, normSq (z (h.swap i))) = mass z :=
      Fintype.sum_equiv h.swap _ _ (fun _ => rfl)
    have u := Finset.sum_congr (s₁ := univ) rfl (fun i _ => pair_mass h x i)
    simp only [sum_add_distrib,he] at u
    change mass (mixStep h x) + mass (mixStep h x) = mass x + mass x at u
    change mass (mixStep h x) = _
    linarith

theorem gap_preserved (p : RealGate I) (x y : I → ℂ) :
    gap (actionQ p x) (actionQ p y) = gap x y := by
  have e : actionQ p x - actionQ p y = actionQ p (x-y) := by
    funext i
    cases p with
    | rev => rfl
    | mix h =>
      simp only [actionQ,mixStep,Pi.sub_apply]
      split <;> ring
  rw [gap,e,mass_preserved]
  rfl

def integerStep : RealGate I → (I → ℤ) → I → ℤ
  | .rev p,x => x ∘ p
  | .mix p,x => fun i => if p.right i then x (p.swap i) - x i else x i + x (p.swap i)

noncomputable def scaleVec (c : ℂ) (x : I → ℤ) : I → ℂ := fun i => c * (x i : ℂ)

theorem step_rep (p : RealGate I) (x : I → ℤ) (c : ℂ) :
    ∃ z, actionQ p (scaleVec c x) = scaleVec z (integerStep p x) := by
  cases p with
  | rev h => exact ⟨c,rfl⟩
  | mix h =>
    refine ⟨factorH*c,?_⟩
    funext i
    simp only [actionQ,integerStep,scaleVec,mixStep]
    split <;> push_cast <;> ring

end
end Om
