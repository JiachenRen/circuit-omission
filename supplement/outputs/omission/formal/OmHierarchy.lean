import OmBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring

/- Finite content of the translated-set simulation of bounded error:
   the witnesses are m+1 shifts. No complexity classes are postulated. -/
namespace Om
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

def covers {m : ℕ} (S : Finset (Bits m)) :=
  ∃ v : Fin (m+1) → Bits m, ∀ x : Bits m, ∃ i, v i + x ∈ S

theorem dense_cover {m : ℕ} (S : Finset (Bits m))
    (h : 2 * (univ \ S).card ≤ 2^m) : covers S := by
  let B := univ \ S
  let miss := fun x : Bits m => univ.filter fun v : Fin (m+1) → Bits m =>
    ∀ i, v i + x ∉ S
  have few (x : Bits m) : (miss x).card ≤ B.card^(m+1) := by
    let f : ↥(miss x) → (Fin (m+1) → ↥B) := fun v i =>
      ⟨v.val i + x,mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp v.property).2 i⟩⟩
    have fi : Function.Injective f := by
      intro v w h'
      exact Subtype.ext (funext fun i => add_right_cancel
        (show v.val i + x = w.val i + x from congrArg Subtype.val (congrFun h' i)))
    have hi := Fintype.card_le_of_injective f fi
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using hi
  by_contra hn
  have sub : univ ⊆ univ.biUnion miss := by
    intro v _
    by_contra hv
    apply hn
    refine ⟨v,fun x => ?_⟩
    by_contra! hmiss
    exact hv (mem_biUnion.mpr ⟨x,mem_univ _,mem_filter.mpr ⟨mem_univ _,hmiss⟩⟩)
  have total := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun x _ => few x))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,card_bits,sum_const,smul_eq_mul,
    card_univ,card_bits] at total
  have hb : (2*B.card)^(m+1) ≤ (2^m)^(m+1) := Nat.pow_le_pow_left h _
  rw [mul_pow,pow_succ 2 m] at hb
  have hp : 0 < (2^m:ℕ)^(m+1) := pow_pos (pow_pos (by decide) _) _
  rw [mul_comm (2^m) 2, mul_assoc] at hb
  omega

theorem sparse_no_cover {m : ℕ} (S : Finset (Bits m))
    (h : (m+1) * S.card < 2^m) : ¬covers S := by
  rintro ⟨v,hv⟩
  let A := fun i => univ.filter fun x => v i + x ∈ S
  have few (i : Fin (m+1)) : (A i).card ≤ S.card := by
    apply card_le_card_of_injOn (fun x => v i + x)
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ he => add_left_cancel he
  have sub : univ ⊆ univ.biUnion A := by
    intro x _
    obtain ⟨i,hi⟩ := hv x
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have ht := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum (fun i _ => few i))
  simp only [sum_const,card_univ,smul_eq_mul,card_bits,Fintype.card_fin] at ht
  exact h.not_le ht

end Om
