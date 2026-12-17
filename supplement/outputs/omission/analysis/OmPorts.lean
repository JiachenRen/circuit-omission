import OmSpecialize

-- Share the initValue equations with specialization during kernel replay.

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- Fixed wiring for a parallel read followed by a deterministic fold.
   A length n+i denotes read i and length n+r is the fold. Padding on a
   read is ignored, and all unused lengths are explicitly totalized.
   These virtual ports must be expanded before counting Boolean work. -/
variable {r w : ℕ}

def prefixPort (read : Word n → Fin r → Bool) (fold : Word n → Word r → Bool) : Oracle :=
  fun k x => if h : n ≤ k then
    let z := fun j => x (Fin.castLE h j)
    if hr : k-n < r then read z ⟨k-n,hr⟩
    else if hx : n+r = k then fold z (fun j => x ⟨n+j.val,by omega⟩) else false
    else false

def fixedBus (yes no : Fin w) (m : ℕ) : Bus w :=
  ⟨true,fun i => if i.val = m then yes else no,id⟩

theorem bus_read (yes no : Fin w) (m : ℕ) (hm : m ≤ w)
    (a b : Oracle) (x : Word w) (hy : x yes = true) (hn : x no = false)
    (k : ℕ) (hk : k ≤ w+1) (hl : m < k) :
    busValue a b (fixedBus yes no m) x k hk =
      b m (fun i => x (Fin.castLE hm i)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [busValue]
    by_cases e : k = m
    · subst k; simp [fixedBus,hy]
    · simp [fixedBus,e,hn]
      exact ih (by omega) (by omega)

def slotW (n r : ℕ) := n+r+3

def panelCPU (n r : ℕ) : Engine n where
  width := n+r+3
  ticks := 2
  load := fun i => if h : i.val < n then .copy ⟨i,h⟩ else .num (decide (i.val = n+r))
  cells := fun i =>
    if i.val < n ∨ i.val = n+r ∨ i.val = n+r+1 then .copy i
    else .query (fixedBus ⟨n+r,by omega⟩ ⟨n+r+1,by omega⟩
      (if i.val < n+r then i.val else n+r))
  output := ⟨n+r+2,by omega⟩

def loaded (n r : ℕ) (x : Word n) : Word (n+r+3) :=
  fun i => initValue x ((panelCPU n r).load i)

def current (a b : Oracle) (x : Word n) (r : ℕ) : Word (n+r+3) :=
  tick a b (panelCPU n r) (loaded n r x)

theorem loaded_left (x : Word n) (i : Fin n) :
    loaded n r x ⟨i,by omega⟩ = x i := by
  simp [loaded,panelCPU,i.isLt,initValue]

theorem loaded_yes (x : Word n) : loaded n r x ⟨n+r,by omega⟩ = true := by
  simp [loaded,panelCPU,initValue]

theorem loaded_no (x : Word n) : loaded n r x ⟨n+r+1,by omega⟩ = false := by
  simp [loaded,panelCPU,initValue,show ¬ n+r+1 < n by omega]

theorem constantCell (a b : Oracle) (x : Word n) (i : Fin (n+r+3))
    (hi : i.val < n ∨ i.val = n+r ∨ i.val = n+r+1) :
    current a b x r i = loaded n r x i := by
  simp only [current,tick,panelCPU,if_pos hi,updateBit]

theorem read_row (a : Oracle) (read : Word n → Fin r → Bool)
    (fold : Word n → Word r → Bool) (x : Word n) (i : Fin r) :
    current a (prefixPort read fold) x r ⟨n+i.val,by omega⟩ = read x i := by
  let j : Fin (n+r+3) := ⟨n+i.val,by omega⟩
  let b := prefixPort read fold
  have stop : ¬ (j.val < n ∨ j.val = n+r ∨ j.val = n+r+1) := by dsimp [j]; omega
  change updateBit a b (loaded n r x) ((panelCPU n r).cells j) = _
  simp only [panelCPU,if_neg stop,if_pos (show j.val < n+r by dsimp [j]; omega),updateBit]
  rw [bus_read _ _ _ j.isLt.le _ _ _ (loaded_yes _) (loaded_no _) _ _ (by omega)]
  have eq : (fun k : Fin n => loaded n r x (Fin.castLE j.isLt.le
      (Fin.castLE (show n ≤ j.val by dsimp [j]; omega) k))) = x := by
    funext k; exact loaded_left x k
  dsimp only [b,prefixPort]
  rw [dif_pos (show n ≤ j.val by dsimp [j]; omega)]
  dsimp only
  rw [dif_pos (show j.val-n < r by dsimp [j]; omega),eq]
  exact congrArg (read x) (Fin.ext (by dsimp [j]; omega))

theorem panel_cpu_exact (a : Oracle) (read : Word n → Fin r → Bool)
    (fold : Word n → Word r → Bool) (x : Word n) :
    execute a (prefixPort read fold) (panelCPU n r) x = fold x (read x) := by
  let b := prefixPort read fold
  let j : Fin (n+r+3) := ⟨n+r+2,by omega⟩
  let s := current a b x r
  have hy : s ⟨n+r,by omega⟩ = true :=
    (constantCell a b x _ (Or.inr (Or.inl rfl))).trans (loaded_yes _)
  have hn : s ⟨n+r+1,by omega⟩ = false :=
    (constantCell a b x _ (Or.inr (Or.inr rfl))).trans (loaded_no _)
  have stop : ¬ (j.val < n ∨ j.val = n+r ∨ j.val = n+r+1) := by dsimp [j]; omega
  change updateBit a b s ((panelCPU n r).cells j) = _
  simp only [panelCPU,if_neg stop,if_neg (show ¬ j.val < n+r by dsimp [j]; omega),updateBit]
  rw [bus_read _ _ _ (by omega) _ _ _ hy hn _ _ (by omega)]
  have eq : (fun k : Fin n => s (Fin.castLE (show n+r ≤ n+r+3 by omega)
      (Fin.castLE (show n ≤ n+r by omega) k))) = x := by
    funext k
    exact (constantCell a b x _ (Or.inl k.isLt)).trans (loaded_left _ _)
  have er : (fun i : Fin r => s ⟨n+i.val,by omega⟩) = read x :=
    funext (read_row a read fold x)
  dsimp only [b,prefixPort]
  rw [dif_pos (show n ≤ n+r by omega)]
  dsimp only
  rw [dif_neg (show ¬n+r-n < r by omega),dif_pos rfl]
  exact congrArg₂ fold eq er

end
end Om
