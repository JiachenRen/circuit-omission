import OmShort

/- Each count compiles into three nested blocks over the membership
   predicate. The output uses an integer numerator with denominator two. -/
namespace Om
open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {b d a : ℕ} {X : Type} [Fintype X] [DecidableEq X]

def testBlock (ι : X → Bits a) (p : X → Short b d Bool) (k : ℕ) : Short b (d+3) Bool :=
  quantify fun hs : Fin (2*(k+1)) → Aff k a =>
    forEvery fun y : Bits k =>
      after (.tab fun i => quantify fun x =>
        after (p x) (fun ok => ok && decide ((hs i).apply (ι x) = y)))
        (fun outcomes => decide (k+1 ≤ (univ.filter fun i => outcomes i = true).card))

def roomFor (a b : ℕ) := ∀ k, k ≤ a → k ≤ b ∧ 2*(k+1)*(k*a+k) ≤ b

theorem block_iff (ι : X → Bits a) (p : X → Short b d Bool) {S : Dispatch b}
    (h : correctTo S (d+3)) (X₀ : Finset X)
    (hp : ∀ x, interp S (p x) = true ↔ x ∈ X₀)
    (hx : Fintype.card X ≤ 2^b) (hr : roomFor a b) (k : ℕ) (hk : k ≤ a) :
    interp S (testBlock ι p k) = true ↔ Test ι X₀ k := by
  have hm : Fintype.card (Fin (2*(k+1)) → Aff k a) ≤ 2^b := by
    rw [Fintype.card_fun,Fintype.card_fin,card_aff,← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) (hr k hk).2
  have hb : Fintype.card (Bits k) ≤ 2^b := by
    rw [card_bits]
    exact Nat.pow_le_pow_right (by decide) (hr k hk).1
  rw [testBlock,quantify_iff h _ hm,Test]
  apply exists_congr
  intro hs
  rw [forEvery_iff (below h) _ hb]
  apply forall_congr'
  intro y
  rw [interp_after,interp]
  simp only [interp_after,decide_eq_true_eq,quantify_iff (below (below h)) _ hx,
    Bool.and_eq_true,hp,binHits]

def numerator (a : ℕ) (pass : Fin (a+1) → Bool) :=
  if pass 0 then 2 ^ Nat.findGreatest
    (fun k => if hk : k ≤ a then pass ⟨k,Nat.lt_succ_of_le hk⟩ = true else False) a else (0 : ℕ)

def countBlock (ι : X → Bits a) (p : X → Short b d Bool) : Short b (d+3) ℝ :=
  after (.tab (fun k : Fin (a+1) => testBlock ι p k.val))
    fun pass => (numerator a pass : ℝ) / 2

theorem same_max (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (n : ℕ) (h : ∀ k, k ≤ n → (P k ↔ Q k)) :
    Nat.findGreatest P n = Nat.findGreatest Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.findGreatest_succ,Nat.findGreatest_succ,ih (fun k hk => h k (by omega))]
    split <;> split <;> first | rfl | tauto | exfalso; have := h (n+1) le_rfl; tauto

theorem countBlock_eq (ι : X → Bits a) (p : X → Short b d Bool) {S : Dispatch b}
    (h : correctTo S (d+3)) (X₀ : Finset X)
    (hp : ∀ x, interp S (p x) = true ↔ x ∈ X₀)
    (hx : Fintype.card X ≤ 2^b) (hr : roomFor a b) :
    interp S (countBlock ι p) = estimate ι X₀ := by
  let pass (k : Fin (a+1)) := interp S (testBlock ι p k.val)
  have yes : pass 0 = true ↔ X₀.Nonempty := by
    rw [show pass 0 = interp S (testBlock ι p 0) from rfl,
      block_iff ι p h X₀ hp hx hr 0 (Nat.zero_le a)]
    refine ⟨fun ht => card_pos.mp ?_,test_zero ι⟩
    have hh := test_sound ι X₀ 0 ht
    norm_num at hh
    omega
  rw [countBlock,interp_after,interp]
  change (numerator a pass : ℝ)/2 = _
  rw [estimate,numerator]
  by_cases nn : X₀.Nonempty
  · rw [if_pos (yes.mpr nn),if_pos nn]
    have he : Nat.findGreatest
        (fun k => if hk : k ≤ a then pass ⟨k,Nat.lt_succ_of_le hk⟩ = true else False) a =
        Nat.findGreatest (Test ι X₀) a := by
      apply same_max
      intro k hk
      rw [dif_pos hk]
      exact block_iff ι p h X₀ hp hx hr k hk
    rw [he]
    push_cast
    rfl
  · rw [if_neg (mt yes.mp nn),if_neg nn]
    simp

theorem enough_room (l : ℕ) (hl : 512 ≤ l) : roomFor (space l) (guess l) := by
  intro k hk
  have h := short_guesses l hl k (space l) hk le_rfl
  exact ⟨h.1,h.2.2⟩

end
end Om
