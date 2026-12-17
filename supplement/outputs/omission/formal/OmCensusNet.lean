import OmTally
import OmDescriptions

/- Actual Boolean network for the padded census, parametric in the
   verifier circuits and the circuit reporting a hash of the flag vector. -/
namespace Om
open ListSearch Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500
variable {r j n K : ℕ} {I : Type}

def andNet (p q : Net r 1) := invBit (gate2 p q)

theorem andNet_eq (a b : Oracle) (p q : Net r 1) (x : Word r) :
    ev a b (andNet p q) x 0 = true ↔ ev a b p x 0 = true ∧ ev a b q x 0 = true := by
  rw [andNet,invBit,ev,ev,ev,ev]
  simp only [Function.comp_apply,gate2_eq]
  simp

theorem andNet_cost (p q : Net r 1) : cost (andNet p q) = cost p + cost q + 16 := by
  simp only [andNet,invBit,gate2,cost]

def everyNet (P : I → Net r 1) : List I → Net r 1
  | [] => .constant (fun _ => true)
  | i::l => andNet (P i) (everyNet P l)

theorem every_eq (a b : Oracle) (x : Word r) (P : I → Net r 1) (l : List I) :
    ev a b (everyNet P l) x 0 = true ↔ ∀ i ∈ l, ev a b (P i) x 0 = true := by
  induction l with
  | nil => simp [everyNet,ev]
  | cons i l ih => rw [everyNet,andNet_eq,ih,List.forall_mem_cons]

theorem every_cost (P : I → Net r 1) (M : ℕ) (hp : ∀ i, cost (P i) ≤ M) (l : List I) :
    cost (everyNet P l) ≤ r+2 + l.length*(M+16) := by
  induction l with
  | nil => simp [everyNet,cost,add_assoc]
  | cons i l ih =>
    rw [everyNet,andNet_cost,List.length_cons,Nat.succ_mul]
    have := hp i
    omega

variable (L : Slot j n ↪ Fin r) (P : Fin j → Net n 1)

def requireFlag (i : Fin j) : Net r 1 :=
  switchBit (col (L (i,none)))
    (.serial (.wires (fun t => L (i,some t))) (P i)) (.constant (fun _ => true))

def zeros (t : Fin r) : Net r 1 :=
  if ∃ i, L i = t then .constant (fun _ => true) else invBit (col t)

def acceptNet (c : ℕ) :=
  andNet (tallyTest (fun i => L (i,none)) c)
    (andNet (everyNet (requireFlag L P) (List.finRange j)) (everyNet (zeros L) (List.finRange r)))

theorem flags_ok (a b : Oracle) (x : Word r) (B : Fin j → Word n → Prop)
    (hp : ∀ i z, ev a b (P i) z 0 = true ↔ B i z) :
    ev a b (everyNet (requireFlag L P) (List.finRange j)) x 0 = true ↔
    ∀ i ∈ flags (flag L x), B i (cert L x i) := by
  rw [every_eq]
  apply forall_congr'
  intro i
  simp only [List.mem_finRange,forall_true_left,requireFlag,switch_eq,flags,mem_filter,
    mem_univ,true_and]
  change (if x (L (i,none)) then ev a b (P i) (cert L x i) 0 else true) = true ↔
    x (L (i,none)) = true → B i (cert L x i)
  cases x (L (i,none)) <;> simp [hp]

theorem zeros_ok (a b : Oracle) (x : Word r) :
    ev a b (everyNet (zeros L) (List.finRange r)) x 0 = true ↔
    ∀ t, t ∉ Set.range L → x t = false := by
  rw [every_eq]
  apply forall_congr'
  intro t
  by_cases hn : t ∈ Set.range L
  · simp only [List.mem_finRange,forall_true_left,zeros,if_pos (show ∃ i, L i = t from hn),ev,hn]
    simp
  · simp only [List.mem_finRange,forall_true_left,zeros,if_neg (show ¬∃ i, L i = t from hn),
      invBit,col,ev,Function.comp_apply,hn]
    simp

theorem accept_eq (a b : Oracle) (x : Word r) (c : ℕ) (B : Fin j → Word n → Prop)
    (hp : ∀ i z, ev a b (P i) z 0 = true ↔ B i z) :
    ev a b (acceptNet L P c) x 0 = true ↔ Accepts L B c x := by
  rw [acceptNet,andNet_eq,andNet_eq,tally_exact,flags_ok L P a b x B hp,zeros_ok]
  rfl

def submitNet (c : ℕ) (H : Net j K) : Net r K :=
  columns K fun i => switchBit (acceptNet L P c)
    (.serial (.wires (fun h => L (h,none))) (.serial H (col i))) (.constant (fun _ => false))

theorem submit_exact (a b : Oracle) (c : ℕ) (H : Net j K) (B : Fin j → Word n → Prop)
    (hp : ∀ i z, ev a b (P i) z 0 = true ↔ B i z) :
    asBits a b (submitNet L P c H) = query L B c (asBits a b H) := by
  funext x i
  simp only [asBits,submitNet,columns_eq,switch_eq,query]
  by_cases ht : Accepts L B c x
  · rw [if_pos ht,if_pos ((accept_eq L P a b x c B hp).mpr ht)]
    rfl
  · rw [if_neg ht,if_neg (mt (accept_eq L P a b x c B hp).mp ht)]
    rfl

section

def acceptBound (r j n M : ℕ) :=
  (3*r+j+4 + j*tallyCost r j + (r+(j+1)+2) + 1) +
  (r+2 + j*(4*r+n+M+52)) + (r+2 + r*(r+28)) + 32

def submitBound (r j n K M A : ℕ) :=
  r + 1 + K * (2 * acceptBound r j n M + 2*r + j + K + A + 36)

theorem accept_bound (c M : ℕ) (hp : ∀ i, cost (P i) ≤ M) :
    cost (acceptNet L P c) ≤ acceptBound r j n M := by
  have hp' (i : Fin j) : cost (requireFlag L P i) ≤ 4*r+n+M+36 := by
    rw [requireFlag,switch_cost,col,cost,cost,cost,cost]
    have := hp i
    omega
  have hz (i : Fin r) : cost (zeros L i) ≤ r+12 := by
    rw [zeros]
    split <;> simp only [invBit,col,cost] <;> omega
  have hf := every_cost _ _ hp' (List.finRange j)
  have hu := every_cost _ _ hz (List.finRange r)
  rw [List.length_finRange] at hf hu
  rw [show 4*r+n+M+36+16 = 4*r+n+M+52 by omega] at hf
  rw [show r+12+16 = r+28 by omega] at hu
  have ht := tally_test_cost (fun i => L (i,none)) c
  rw [acceptNet,andNet_cost,andNet_cost,acceptBound]
  omega

theorem submit_bound (c : ℕ) (H : Net j K) (M A : ℕ)
    (hp : ∀ i, cost (P i) ≤ M) (hh : cost H ≤ A) :
    cost (submitNet L P c H) ≤ submitBound r j n K M A := by
  apply columns_bound _ (2*acceptBound r j n M + 2*r + j + K + A + 35)
  intro i
  rw [switch_cost,cost,cost,cost,col,cost,cost]
  have := accept_bound L P c M hp
  omega

theorem submit_description (c : ℕ) (H : Net j K) (M A : ℕ)
    (hp : ∀ i, cost (P i) ≤ M) (hh : cost H ≤ A) :
    (encodeNet (submitNet L P c H)).length ≤ descCap (submitBound r j n K M A) := by
  have h := submit_bound L P c H M A hp hh
  exact (sizeB _).1.trans (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 8 h))

end
end Om
