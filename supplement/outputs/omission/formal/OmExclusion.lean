import OmHash
import HashExclusion

/- R39 (5): exclusions for all linear hashes confine a set to at most (2^K - 1)^2 words. -/
namespace Om
open Finset

theorem excluded_card {V : Type} [Fintype V] [DecidableEq V] {K b : ℕ}
    (enc : V → Bits b) (henc : Function.Injective enc) (e : Mat K b → Bits K) :
    (univ.filter fun v : V => ∀ A : Mat K b, A.mulVec (enc v) ≠ e A).card ≤ (2 ^ K - 1) ^ 2 := by
  have hw : 2^K - 1 + 1 = 2^K := Nat.sub_add_cancel (by exact Nat.one_le_pow _ _ (by decide))
  apply HashExclusion.card_le_sq _ univ univ_nonempty (fun A v => A.mulVec (enc v)) e _
    (by rw [card_bits,hw])
  · intro A _ h
    obtain ⟨v,hv,hve⟩ := mem_image.mp h
    exact (mem_filter.mp hv).2 A hve
  · intro v _ w _ hv
    rw [hw,card_univ]
    exact (linear_collision K b _ _ (henc.ne hv)).le

end Om
