import OmWitness
import OmRoute

/- The finite Skolem-circuit step. One circuit serves every universal
   input. Each prefix circuit is used once and its state is shared. -/
namespace Om
open ListSearch
set_option maxHeartbeats 1350000
variable {m n : ℕ}

def writeNet (n k : ℕ) : Net (n+1) n :=
  .wires (fun i => if i.val = k then Fin.natAdd n 0 else Fin.castAdd 1 i)

theorem write_exact (a b : Oracle) (x : Word n) (y : Word 1) (k : ℕ) :
    ev a b (writeNet n k) (Fin.append x y) = extendAt x k (y 0) := by
  funext i
  by_cases he : i.val = k <;> simp [ev,writeNet,extendAt,he,Fin.append_right,Fin.append_left]

theorem prefix_tail (t : ℕ → Word n → Bool) (k : ℕ) (i : Fin n) (hi : k ≤ i.val) :
    prefixScan t k i = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixScan,extendAt,show i.val ≠ k by omega,ih (by omega)]

theorem prefix_zero (t : ℕ → Word n → Bool) (k : ℕ) :
    extendAt (prefixScan t k) k false = prefixScan t k := by
  funext i
  by_cases he : i.val = k
  · simp only [extendAt,if_pos he,prefix_tail t k i he.ge]
  · simp [extendAt,he]

def advanceNet (m n k : ℕ) (T : Net (m+n) 1) : Net (m+n) n :=
  .serial (.pair (.wires (Fin.natAdd m)) (invBit T)) (writeNet n k)

def certify (m n : ℕ) (T : ℕ → Net (m+n) 1) : ℕ → Net m n
  | 0 => .constant (fun _ => false)
  | k+1 => .serial (.pair (.wires id) (certify m n T k)) (advanceNet m n k (T (k+1)))

theorem certify_eq (a b : Oracle) (T : ℕ → Net (m+n) 1) (y : Word m) (k : ℕ) :
    ev a b (certify m n T k) y =
      prefixScan (fun j z => ev a b (T j) (Fin.append y z) 0) k := by
  let test := fun j (z : Word n) => ev a b (T j) (Fin.append y z) 0
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [certify,ev,ev,ih,advanceNet,ev,ev,ev,write_exact,prefixScan,prefix_zero]
    have h (z : Word n) : ev a b (.wires (Fin.natAdd m)) (Fin.append y z) = z := by
      funext i
      exact Fin.append_right y z i
    change extendAt (ev a b (.wires (Fin.natAdd m)) (Fin.append y (prefixScan test k))) k _ =
      extendAt (prefixScan test k) k _
    rw [h]
    simp [invBit,ev]

theorem certify_bound (T : ℕ → Net (m+n) 1) (s k : ℕ) (h : ∀ i, i ≤ k → cost (T i) ≤ s) :
    cost (certify m n T k) ≤ m+n+1 + k*(s+3*m+4*n+20) := by
  induction k with
  | zero => simp [certify,cost]
  | succ k ih =>
    have prev := ih fun i hi => h i (by omega)
    have next := h (k+1) le_rfl
    simp only [certify,cost,advanceNet,invBit,writeNet]
    nlinarith

theorem certify_plain (T : ℕ → Net (m+n) 1) (k : ℕ)
    (h : ∀ i, i ≤ k → baseOnly (T i)) : baseOnly (certify m n T k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [certify]
    exact ⟨⟨trivial,ih (fun i hi => h i (by omega))⟩,⟨⟨trivial,⟨h _ le_rfl,⟨trivial,trivial⟩⟩⟩,trivial⟩⟩

theorem skolem_circuit (a b : Oracle) (φ : Word m → Word n → Bool)
    (T : ℕ → Net (m+n) 1) (s : ℕ)
    (plain : ∀ i, i ≤ n → baseOnly (T i)) (size : ∀ i, i ≤ n → cost (T i) ≤ s)
    (ok : ∀ y k, k ≤ n → ∀ z, ev a b (T k) (Fin.append y z) 0 = true ↔
      ∃ v, φ y v = true ∧ agrees k z v) :
    (∀ y, ∃ z, φ y z = true) ↔
      ∃ C : Net m n, baseOnly C ∧ cost C ≤ m+n+1 + n*(s+3*m+4*n+20) ∧
        ∀ y, φ y (ev a b C y) = true := by
  constructor
  · intro h
    refine ⟨certify m n T n,certify_plain T n plain,certify_bound T s n size,fun y => ?_⟩
    rw [certify_eq]
    exact (scan_exact _ _ (ok y)).mpr (h y)
  · rintro ⟨C,_,_,h⟩ y
    exact ⟨_,h y⟩

end Om
