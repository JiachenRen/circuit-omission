import OmSchedule

/- Execute a structural charge along the actual continuations, including
   every tabulated value. At bottom, pay for every word separately.
   At the outer scale pay once for compilation plus a full smaller run
   times the worst body charge. This is a repetition bound only. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2250000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
variable {b d l n : ℕ} {X : Type}

abbrev QuestionCost (b : ℕ) :=
  ℕ → (Word b → Bool) → (Word b → ℕ) → ℕ

def bill (S : Dispatch b) (fee : QuestionCost b) : {d : ℕ} → {X : Type} → Short b d X → ℕ
  | _,_,.ret _ => 1
  | _,_,.seq p q => bill S fee p + bill S fee (q (interp S p)) + 1
  | _,_,@Short.tab _ _ _ _ _ p => 1 + ∑ i, bill S fee (p i)
  | _,_,.up p => bill S fee p
  | d+1,_,.question p => 1 + fee d (fun w => interp S (p w)) (fun w => bill S fee (p w))

theorem bill_bound (S : Dispatch b) (fee : QuestionCost b) (B : ℕ)
    (hf : ∀ i p c, fee i p c ≤ B * univ.sup c) (q : Short b d X) :
    bill S fee q ≤ visits S B q := by
  induction q with
  | ret => rw [bill,visits]
  | seq p q ih jh =>
    rw [bill,visits]
    exact Nat.add_le_add_right (Nat.add_le_add ih (jh _)) _
  | tab p ih =>
    rw [bill,visits]
    exact Nat.add_le_add_left (sum_le_sum (fun i _ => ih i)) _
  | up p ih => rw [bill,visits]; exact ih
  | question p ih =>
    rw [bill,visits]
    apply Nat.add_le_add_left
    apply (hf ..).trans
    apply Nat.mul_le_mul_left
    exact Finset.sup_le (fun i hi => (ih i).trans (Finset.le_sup (f := fun w => visits S B (p w)) hi))

def exhaustive (b : ℕ) : QuestionCost b := fun _ _ c => ∑ w, c w

theorem exhaust_bound (S : Dispatch b) (q : Short b d X) :
    bill S (exhaustive b) q ≤ visits S (2^b) q := by
  apply bill_bound
  intro _ _ c
  apply (sum_le_sum (s := univ) (fun w hw => Finset.le_sup (f := c) hw)).trans
  simp [Word,Fintype.card_fun]

def insideBill (l : ℕ) (E : Inner l) (i : ℕ) (p : Word (guess l) → Bool) :=
  if hi : i < 7 then
    let f := padShort l p
    bill (brute _) (exhaustive _) (program (resize l) f (E ⟨i,hi⟩ f))
  else 0

theorem inside_bound (E : Inner l) (i : ℕ) (p : Word (guess l) → Bool) :
    insideBill l E i p ≤ innerWork l := by
  rw [insideBill,innerWork]
  split
  · exact (exhaust_bound ..).trans (schedule_bound ..)
  · exact Nat.zero_le _

def nestedFee (l : ℕ) (E : Inner l) : QuestionCost (guess l) :=
  fun i p c => (insideBill l E i p+1)*univ.sup c

def decisionBill (l : ℕ) (φ : Ver l) (e : Responses l) (E : Inner l) :=
  bill (plug l E) (nestedFee l E) (program l φ e)

theorem decision_bound (φ : Ver l) (e : Responses l) (E : Inner l) :
    decisionBill l φ e E ≤ scheduleWork l (innerWork l+1) := by
  apply le_trans _ (schedule_bound _ (plug l E) _ φ e)
  apply bill_bound
  exact fun i p c => Nat.mul_le_mul_right _ (Nat.add_le_add_right (inside_bound E i p) 1)

def prefixBill (hn : n ≤ 2^l) (φ : Word n → Bool) (e : PrefixReplies n l)
    (E : ℕ → Word n → Inner l) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := prefixScan (fun j z => nested l (trial hn φ j z) (e j z) (E j z)) k
    let y := extendAt x k false
    prefixBill hn φ e E k + (decisionBill l (trial hn φ (k+1) y) (e (k+1) y) (E (k+1) y)+1)

theorem prefix_bill_bound (hn : n ≤ 2^l) (φ : Word n → Bool) (e : PrefixReplies n l)
    (E : ℕ → Word n → Inner l) (k : ℕ) :
    prefixBill hn φ e E k ≤ totalWork l k := by
  induction k with
  | zero => rw [prefixBill,totalWork,zero_add,one_mul]; omega
  | succ k ih =>
    rw [prefixBill,totalWork,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.add_le_add_right (decision_bound ..) 1)


def paddedLog (n : ℕ) := max 1 (Nat.clog 2 n)

theorem pad_range (n : ℕ) : n ≤ 2^paddedLog n ∧ 2^paddedLog n ≤ 2*(n+1) := by
  constructor
  · exact (Nat.le_pow_clog (by decide : 1 < 2) n).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right ..))
  · by_cases hn : 1 < n
    · have hc := Nat.clog_pos (by decide : 1 < 2) hn
      have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
      rw [paddedLog,max_eq_right hc,← Nat.succ_pred_eq_of_pos hc,pow_succ]
      omega
    · rw [paddedLog,Nat.clog_of_right_le_one (by omega),max_eq_left (by decide),pow_one]
      omega

theorem pad_poly : Poly (fun n => 2^paddedLog n) :=
  Poly.bound (fun n => (pad_range n).2) (Poly.times (Poly.const 2)
    (Poly.plus Poly.input (Poly.const 1)))

def envelope (cut n : ℕ) :=
  if cut ≤ paddedLog n then totalWork (paddedLog n) n else (n+1)*(2^(2^paddedLog n)+1)

theorem envelope_poly (cut : ℕ) (hc : 2^512 ≤ cut) : Poly (envelope cut) := by
  let l := fun n => max cut (paddedLog n)
  have hp : Poly (fun n => 2^l n) := by
    apply Poly.bound _ (Poly.plus (Poly.const (2^cut)) pad_poly)
    intro n
    dsimp only [l]
    rcases le_total cut (paddedLog n) with h|h
    · rw [max_eq_right h]; exact Nat.le_add_left ..
    · rw [max_eq_left h]; exact Nat.le_add_right ..
  have hh := nested_poly (l := l) (fun _ => hc.trans (le_max_left ..)) hp Poly.input
  have hs := Poly.times (Poly.plus Poly.input (Poly.const 1)) (Poly.const (2^2^cut+1))
  apply Poly.bound _ (Poly.plus hh hs)
  intro n
  dsimp only [envelope,id,l]
  split
  · rename_i h
    rw [max_eq_right h]
    exact Nat.le_add_right ..
  · rename_i h
    have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge h)
    have hex := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right hex 1)).trans (Nat.le_add_left ..)

theorem all_sizes : ∃ W : ℕ → ℕ, Poly W ∧ ∀ n, let l := paddedLog n
    ∀ (φ : Word n → Bool) (e : PrefixReplies n l) (E : ℕ → Word n → Inner l),
      (if 2^512 ≤ l then prefixBill (pad_range n).1 φ e E n
       else (n+1)*((univ : Finset (Word (2^l))).card+1)) ≤ W n := by
  refine ⟨envelope (2^512),envelope_poly _ le_rfl,?_⟩
  intro n l φ e E
  dsimp only [l,envelope]
  split
  · exact prefix_bill_bound ..
  · simp [Word,Fintype.card_fun]

end
end Om
