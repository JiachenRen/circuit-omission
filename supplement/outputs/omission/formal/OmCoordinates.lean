import OmShortIndex
import Mathlib.FieldTheory.Finite.GaloisField

/- Every finite binary vector space of the specified size embeds
   additively in the allotted word, including a product of field copies. -/
namespace Om
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1400
variable {b j : ℕ} {T : Type} [AddCommGroup T] [Fintype T] [Module (ZMod 2) T]

theorem binary_coordinates (h : Fintype.card T ≤ 2^b) :
    ∃ f : T →+ Bits b, Function.Injective f := by
  let d := FiniteDimensional.finrank (ZMod 2) T
  let e := (FiniteDimensional.finBasis (ZMod 2) T).equivFun
  have hd : d ≤ b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← card_bits d,← Fintype.card_congr e.toEquiv]
    exact h
  let z (x : T) (i : Fin b) := if hi : i.val < d then e x ⟨i.val,hi⟩ else 0
  refine ⟨⟨⟨z,?_⟩,?_⟩,?_⟩
  · funext i
    simp [z]
  · intro x y
    funext i
    simp only [z,map_add,Pi.add_apply]
    split <;> simp
  · intro x y he
    apply e.injective
    funext i
    have hp : z x (Fin.castLE hd i) = z y (Fin.castLE hd i) :=
      congrFun he (Fin.castLE hd i)
    simpa [z,d] using hp

theorem additive_bits (h : Fintype.card T ≤ 2^b) :
    ∃ f : T →+ Bits b, ∀ x, blockBits b x = f x := by
  have hh := binary_coordinates h
  exact ⟨hh.choose,fun x => by rw [blockBits,dif_pos hh]⟩

theorem additive_packed {F : Type} [Field F] [Fintype F] [Module (ZMod 2) F]
    {U : Finset F} (h : Fintype.card (BWord U) ≤ 2^b) :
    ∃ f : BWord U →+ Bits b, ∀ x, packed b x = f x := by
  by_cases hc : coordinatesFit F U.card b
  · obtain ⟨g,hg⟩ := additive_bits hc.1
    let u := Fintype.equivFin F
    let f : BWord U → Bits b := tile u g
    have zero : f 0 = 0 := by
      funext i
      simp [f,tile]
    have add (x y : BWord U) : f (x+y) = f x + f y := by
      funext i
      simp only [f,tile,Pi.add_apply]
      split <;> simp
    refine ⟨⟨⟨f,zero⟩,add⟩,?_⟩
    intro x
    change packed b x = tile u g x
    rw [packed,if_pos hc,funext hg]
  · simpa only [packed,if_neg hc] using additive_bits h


variable {F : Type} [Field F]

def piece (i : Fin j) (u : F) : F := u^i.val

theorem code_sum (z : Fin j → Bool) (u : F) :
    codeword z u = ∑ i, if z i then piece i u else 0 := by
  rw [codeword,SatGrid.encode,Polynomial.eval_finset_sum]
  apply sum_congr rfl
  intro i _
  cases z i <;> simp [Polynomial.eval_monomial,piece]

theorem block_sum (U : Finset F) (z : Fin j → Bool) :
    restrictW (codeword z) U =
      ∑ i, if z i then restrictW (piece i) U else 0 := by
  funext v
  rw [sum_apply]
  simp only [restrictW,code_sum]
  apply sum_congr rfl
  intro i _
  split <;> rfl

end
end Om
