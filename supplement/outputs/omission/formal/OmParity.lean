import OmTally

/- Input parities with shared accumulation. The saved accumulator is
   read twice by a two-input network rather than copied as a formula. -/
namespace Om
open ListSearch Finset
section
set_option maxHeartbeats 1750000
set_option maxRecDepth 1300
variable {r j K : ℕ}

def toggle (i : Fin r) (p : Net r 1) : Net r 1 :=
  .serial (.pair (col i) p)
    (switchBit (col (0 : Fin 2)) (invBit (col (1 : Fin 2))) (col (1 : Fin 2)))

theorem toggle_eq (a b : Oracle) (x : Word r) (i : Fin r) (p : Net r 1) :
    ev a b (toggle i p) x 0 = if x i then !(ev a b p x 0) else ev a b p x 0 := by
  rw [toggle,ev,ev,switch_eq]
  simp [col,invBit,ev,Fin.append,Fin.addCases]
  rfl

theorem toggle_cost (i : Fin r) (p : Net r 1) :
    cost (toggle i p) ≤ cost p + (r+70) := by
  rw [toggle,cost,cost,switch_cost]
  simp only [col,cost,invBit]
  omega

def parity : (j : ℕ) → (Fin j → Fin r) → Bits j → Net r 1
  | 0,_,_ => .constant (fun _ => false)
  | j+1,u,w =>
    let p := parity j (u ∘ Fin.succ) (w ∘ Fin.succ)
    if w 0 = 0 then p else toggle (u 0) p

theorem binary_value (v : ZMod 2) : v = 0 ∨ v = 1 := by
  have h := ZMod.val_lt v
  rcases (show v.val = 0 ∨ v.val = 1 by omega) with h|h
  · left; exact ZMod.val_injective _ h
  · right; exact ZMod.val_injective _ h

def bitZ (x : Bool) : ZMod 2 := if x then 1 else 0

theorem parity_eq (a b : Oracle) (x : Word r) (u : Fin j → Fin r) (w : Bits j) :
    bitZ (ev a b (parity j u w) x 0) = ∑ i, if x (u i) then w i else 0 := by
  induction j with
  | zero => simp [parity,ev,bitZ]
  | succ j ih =>
    rw [parity,Fin.sum_univ_succ]
    have hp := ih (u ∘ Fin.succ) (w ∘ Fin.succ)
    simp only [Function.comp_apply] at hp
    rw [← hp]
    rcases binary_value (w 0) with h|h
    · simp [h]
    · rw [if_neg (by rw [h]; decide),toggle_eq,h]
      cases x (u 0) <;> cases ev a b (parity j (u ∘ Fin.succ) (w ∘ Fin.succ)) x 0 <;>
        decide

theorem parity_cost (u : Fin j → Fin r) (w : Bits j) :
    cost (parity j u w) ≤ r+2 + j*(r+70) := by
  induction j with
  | zero => simp [parity,cost,add_assoc]
  | succ j ih =>
    rw [parity,Nat.succ_mul]
    have hp := ih (u ∘ Fin.succ) (w ∘ Fin.succ)
    split
    · omega
    · exact (toggle_cost ..).trans (by omega)

end
end Om
