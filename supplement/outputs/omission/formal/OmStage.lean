import OmHybrid
import OmStageSize
import OmWorlds

/- Simultaneous choice for a family of full table addresses. Distinct
   bits of the same answer always refer to one and the same word. -/
namespace Om
open ListSearch Finset
noncomputable section
set_option maxHeartbeats 1450000
variable {A T I : Type} [Fintype I]

abbrev Port (A : Type) {T : Type} (r : T → ℕ) :=
  Sum A (Σ c, Fin (width (r c)))

abbrev Menu {T : Type} (r : T → ℕ) := ∀ c, Bits (width (r c))

def joined {r : T → ℕ} (a : A → Bool) (y : Menu r) : Port A r → Bool
  | .inl i => a i
  | .inr ⟨c,i⟩ => decide (y c i = 1)

def SmallStage (n b m : ℕ) :=
  1 ≤ m ∧ 2304 * m * (n^b)^2 < 2^n ∧
  ∀ r d : ℕ, (2^width r - 2)*d ≤ 2 * 2^n → d ≤ 2^r * n^b → d ≤ m

theorem cofinal_stage (b cut : ℕ) : ∃ n m, cut < n ∧ SmallStage n b m :=
  stage_size b cut

theorem constrained_choice {K r q : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hk : 2 ≤ K) (base : Word r → Bits K) (alt : W → Word r → Bits K)
    (reach : Word r → Finset W) (size : ∀ x, (reach x).card ≤ q)
    (same : ∀ x u, u ∉ reach x → alt u x = base x)
    (lock : Prop) (old : Bits K) (good : lock → Legal base old ∧ ∀ u, Legal (alt u) old) :
    ∃ y, ∃ z : W → Bits K, (Legal base y ∧ (lock → y = old)) ∧
      (∀ u, Legal (alt u) (z u) ∧ (lock → z u = old)) ∧
      (2^K - 2) * (univ.filter fun u => z u ≠ y).card ≤ 2 * Fintype.card W ∧
      (univ.filter fun u => z u ≠ y).card ≤ 2^r * q := by
  by_cases h : lock
  · refine ⟨old,fun _ => old,⟨(good h).1,fun _ => rfl⟩,fun u => ⟨(good h).2 u,fun _ => rfl⟩,?_⟩
    simp
  · obtain ⟨y,z,hy,hz,hp,hq⟩ := world_choice hk base alt q reach size same
    exact ⟨y,z,⟨hy,by simp [h]⟩,fun u => ⟨hz u,by simp [h]⟩,hp,hq⟩

theorem defeat (n b m : ℕ) (scale : SmallStage n b m)
    (r : T → ℕ) (a : A → Bool) (a' : Word n → A → Bool)
    (base : ∀ c, Word (r c) → Bits (width (r c)))
    (alt : Word n → ∀ c, Word (r c) → Bits (width (r c)))
    (baseFew : ∀ i, (univ.filter fun u => a' u i ≠ a i).card ≤ 1)
    (reach : ∀ c, Word (r c) → Finset (Word n))
    (size : ∀ c x, (reach c x).card ≤ n^b)
    (same : ∀ c x u, u ∉ reach c x → alt u c x = base c x)
    (lock : T → Prop) (old : Menu r)
    (good : ∀ c, lock c → Legal (base c) (old c) ∧ ∀ u, Legal (alt u c) (old c))
    (x : I → ℂ) (hx : mass x = 1) (rs : List (RoundQ I (Port A r))) (S : Finset I)
    (clock : rs.length ≤ n^b) :
    (∃ y : Menu r, (∀ c, Legal (base c) (y c) ∧ (lock c → y c = old c)) ∧
      13/24 ≤ prob S (qrun x (joined a y) rs)) ∨
    ∃ u, ∃ y : Menu r, (∀ c, Legal (alt u c) (y c) ∧ (lock c → y c = old c)) ∧
      prob S (qrun x (joined (a' u) y) rs) < 5/8 := by
  choose y z hy hz h1 h2 using fun c => constrained_choice (le_max_left 2 _)
    (base c) (fun u => alt u c) (reach c) (size c) (same c) (lock c) (old c) (good c)
  have hw : Fintype.card (Word n) = 2^n := by simp [Word,Fintype.card_fun]
  let g (u : Word n) := joined (a' u) (r := r) (fun c => z c u)
  have hm (i : Port A r) : (univ.filter fun u => g u i ≠ joined a (r := r) y i).card ≤ m := by
    rcases i with i | ⟨c,i⟩
    · exact (baseFew i).trans scale.1
    have h := h1 c
    rw [hw] at h
    apply le_trans _ (scale.2.2 (r c) _ h (h2 c))
    apply card_le_card
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _,fun e => (mem_filter.mp hu).2 ?_⟩
    simp [g,joined,e]
  have cap : 2304 * m * rs.length^2 < Fintype.card (Word n) := by
    rw [hw]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left clock 2)).trans_lt scale.2.1
  rcases stage_failure _ g m hm x hx rs S cap with h | ⟨u,h⟩
  · exact Or.inl ⟨y,hy,h⟩
  · exact Or.inr ⟨u,fun c => z c u,fun c => hz c u,h⟩

end
end Om
