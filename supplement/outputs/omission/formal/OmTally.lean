import OmRoute

/- Compile exact census equality by a shared one-hot register. The first
   r wires always retain the input. The j+1 other wires are updated once
   per flag. No duplication of previous stages is charged as free. -/
namespace Om
open ListSearch Finset
set_option maxHeartbeats 1450000
set_option maxRecDepth 1300
variable {r j : ℕ}

def col (i : Fin r) : Net r 1 := .wires fun _ => i

def columns : (j : ℕ) → (Fin j → Net r 1) → Net r j
  | 0,_ => .constant (fun _ => false)
  | j+1,P => .pair (columns j (fun i => P (Fin.castAdd 1 i))) (P (Fin.last j))

theorem columns_eq (a b : Oracle) (x : Word r) (P : Fin j → Net r 1) (i : Fin j) :
    ev a b (columns j P) x i = ev a b (P i) x 0 := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    rw [columns,ev]
    refine Fin.addCases (fun u => ?_) (fun v => ?_) i
    · rw [Fin.append_left]
      exact ih _ _
    · rw [Fin.append_right]
      have e : v = (0 : Fin 1) := Subsingleton.elim _ _
      subst v
      rfl

theorem columns_bound (P : Fin j → Net r 1) (M : ℕ) (h : ∀ i, cost (P i) ≤ M) :
    cost (columns j P) ≤ r+1 + j*(M+1) := by
  induction j with
  | zero => simp [columns,cost]
  | succ j ih =>
    rw [columns,cost]
    have hc := ih (fun i => P (Fin.castAdd 1 i)) (fun i => h _)
    rw [Nat.succ_mul]
    have := h (Fin.last j)
    omega

def high (j c : ℕ) : Word (j+1) := fun i => decide (i.val = c)

def lag (r : ℕ) (i : Fin (j+1)) : Net (r+(j+1)) 1 :=
  if i.val = 0 then .constant (fun _ => false)
  else col (Fin.natAdd r ⟨i.val-1,by omega⟩)

def rotate (j : ℕ) (u : Fin r) : Net (r+(j+1)) (r+(j+1)) :=
  .pair (.wires (Fin.castAdd (j+1)))
    (columns (j+1) fun i => switchBit (col (Fin.castAdd (j+1) u)) (lag r i) (col (Fin.natAdd r i)))

theorem rotate_eq (a b : Oracle) (x : Word r) (u : Fin r) (c : ℕ) :
    ev a b (rotate j u) (Fin.append x (high j c)) =
    Fin.append x (high j (if x u then c+1 else c)) := by
  have keep : ev a b (.wires (Fin.castAdd (j+1))) (Fin.append x (high j c)) = x :=
    funext fun i => Fin.append_left _ _ i
  rw [rotate,ev,keep]
  apply congrArg (Fin.append x)
  funext i
  rw [columns_eq,switch_eq]
  simp only [col,ev,Function.comp_apply,Fin.append_left,Fin.append_right]
  cases x u with
  | false => rfl
  | true =>
    rw [if_pos rfl,if_pos rfl,lag]
    split
    · rename_i he
      simp [ev,high,he]
    · rename_i h
      rw [col,ev,Function.comp_apply,Fin.append_right]
      simp only [high]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega

def tally (j : ℕ) : List (Fin r) → Net r (r+(j+1))
  | [] => .pair (.wires id) (.constant (high j 0))
  | i::l => .serial (tally j l) (rotate j i)

def tallyCost (r j : ℕ) := (r+(j+1)+r+1) + (r+(j+1)+1 +
    (j+1)*(4*(r+(j+1)+2)+29)) + 2

theorem tally_bound (l : List (Fin r)) :
    cost (tally j l) ≤ 3*r+j+4 + l.length*tallyCost r j := by
  induction l with
  | nil => simp only [tally,cost,List.length_nil]; omega
  | cons i l ih =>
    have cap (u : Fin (j+1)) : cost (lag r u) ≤ r+(j+1)+2 := by
      rw [lag]; split <;> simp [cost,col,add_assoc]
    rw [tally,cost,rotate,cost,cost,List.length_cons,Nat.succ_mul]
    have hc := columns_bound (r := r+(j+1)) (j := j+1)
      (fun u => switchBit (col (Fin.castAdd (j+1) i)) (lag r u) (col (Fin.natAdd r u)))
      (4*(r+(j+1)+2)+28) (by
        intro u
        rw [switch_cost,col,col,cost,cost]
        have := cap u
        omega)
    unfold tallyCost at *
    nlinarith

section

theorem tally_eq (a b : Oracle) (x : Word r) (p : Fin j → Fin r) (l : List (Fin j)) (h : l.Nodup) :
    ev a b (tally j (l.map p)) x =
      Fin.append x (high j (l.toFinset.filter fun i => x (p i) = true).card) := by
  induction l with
  | nil => simp [tally,ev]
  | cons i l ih =>
    rw [List.map_cons,tally,ev,ih (List.nodup_cons.mp h).2,rotate_eq,List.toFinset_cons,filter_insert]
    have hn : i ∉ l.toFinset.filter (fun k => x (p k) = true) := by
      simp [(List.nodup_cons.mp h).1]
    split <;> simp_all only [card_insert_of_not_mem hn,if_true,if_false]

def tallyTest (p : Fin j → Fin r) (c : ℕ) : Net r 1 :=
  if hc : c ≤ j then
    .serial (tally j ((List.finRange j).map p)) (col (Fin.natAdd r ⟨c,Nat.lt_succ_of_le hc⟩))
  else .constant (fun _ => false)

theorem tally_exact (a b : Oracle) (x : Word r) (p : Fin j → Fin r) (c : ℕ) :
    ev a b (tallyTest p c) x 0 = true ↔ (flags (x ∘ p)).card = c := by
  rw [tallyTest]
  split
  · rw [ev,tally_eq _ _ _ _ _ (List.nodup_finRange _),col,ev,Function.comp_apply,Fin.append_right]
    have he : (List.finRange j).toFinset = univ := by ext; simp [List.mem_finRange]
    rw [he,high,decide_eq_true_eq,eq_comm]
    rfl
  · have hh := card_le_univ (flags (x ∘ p))
    rw [Fintype.card_fin] at hh
    have hne : (flags (x ∘ p)).card ≠ c := by omega
    simp [ev,hne]

theorem tally_test_cost (p : Fin j → Fin r) (c : ℕ) :
    cost (tallyTest p c) ≤ 3*r+j+4 + j*tallyCost r j + (r+(j+1)+2) + 1 := by
  rw [tallyTest]
  split
  · rw [cost,col,cost]
    have h := tally_bound (j := j) ((List.finRange j).map p)
    rw [List.length_map,List.length_finRange] at h
    omega
  · rw [cost]; omega

end
end Om
