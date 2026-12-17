import OmHistory
import OmReliability

/- Search by fixing one bit at a time, using the padded history solver.
   The answer to each attempted prefix can use its own description. -/
namespace Om
open ListSearch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 1200
variable {n l : ℕ}

def agrees (k : ℕ) (x y : Word n) := ∀ i : Fin n, i.val < k → x i = y i

def extendAt (x : Word n) (k : ℕ) (b : Bool) : Word n :=
  fun i => if i.val = k then b else x i

def prefixScan (test : ℕ → Word n → Bool) : ℕ → Word n
  | 0 => fun _ => false
  | k+1 =>
    let x := prefixScan test k
    extendAt x k (!(test (k+1) (extendAt x k false)))

theorem scan_exact (φ : Word n → Bool) (test : ℕ → Word n → Bool)
    (ok : ∀ k, k ≤ n → ∀ x, test k x = true ↔ ∃ y, φ y = true ∧ agrees k x y) :
    φ (prefixScan test n) = true ↔ ∃ y, φ y = true := by
  refine ⟨fun h => ⟨_,h⟩,fun hsat => ?_⟩
  have go (k : ℕ) (hk : k ≤ n) : ∃ y, φ y = true ∧ agrees k (prefixScan test k) y := by
    induction k with
    | zero =>
      obtain ⟨y,hy⟩ := hsat
      exact ⟨y,hy,fun i h => by omega⟩
    | succ k ih =>
      obtain ⟨y,hy,ha⟩ := ih (by omega)
      let x := prefixScan test k
      rw [prefixScan]
      change ∃ z, φ z = true ∧ agrees (k+1)
        (extendAt x k (!(test (k+1) (extendAt x k false)))) z
      cases ht : test (k+1) (extendAt x k false) with
      | true => exact (ok _ hk _).mp ht
      | false =>
        refine ⟨y,hy,fun i hi => ?_⟩
        by_cases he : i.val = k
        · simp only [extendAt,he,if_true,Bool.not_false]
          by_contra hne
          have nf : y i = false := by cases h : y i <;> simp_all only [not_true_eq_false]
          have ht' := (ok _ hk (extendAt x k false)).mpr (by
            refine ⟨y,hy,fun j hj => ?_⟩
            by_cases hj' : j.val = k
            · have hji : j = i := Fin.ext (hj'.trans he.symm)
              subst j
              simp [extendAt,he,nf]
            · rw [extendAt,if_neg hj']
              exact ha j (by omega))
          simp [ht] at ht'
        · rw [extendAt,if_neg he]
          exact ha i (by omega)
  obtain ⟨y,hy,ha⟩ := go n le_rfl
  rw [show prefixScan test n = y from funext fun i => ha i i.isLt]
  exact hy

def trial (hn : n ≤ 2^l) (φ : Word n → Bool) (k : ℕ) (x : Word n)
    (z : Word (2^l)) : Bool :=
  let y := fun i => z (Fin.castLE hn i)
  φ y && decide (agrees k x y)

theorem trial_exact (hn : n ≤ 2^l) (φ : Word n → Bool) (k : ℕ) (x : Word n) :
    (∃ z, trial hn φ k x z = true) ↔ ∃ y, φ y = true ∧ agrees k x y := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨fun ⟨z,h⟩ => ⟨_,h⟩,fun ⟨y,h⟩ => ?_⟩
  let z : Word (2^l) := fun i => if hi : i.val < n then y ⟨i.val,hi⟩ else false
  have back : (fun i : Fin n => z (Fin.castLE hn i)) = y := by
    funext i
    simp [z]
  exact ⟨z,by rw [back]; exact h⟩

abbrev PrefixReplies (n l : ℕ) := ℕ → Word n → Responses l

def prefixQuery (hl : 512 ≤ l) (hn : n ≤ 2^l) (φ : Word n → Bool)
    (k : ℕ) (x : Word n) (u : Trail (Small l)) (c : ℕ) (U : Finset (Large l))
    (A : Mat (width (wires l)) (space l)) :=
  query (slots l hl) (batch (ordering l) (remaining (trial hn φ k x) u)) c
    (hashReport (space l) U A)

def witness (hn : n ≤ 2^l) (φ : Word n → Bool) (e : PrefixReplies n l) :=
  prefixScan (fun k x => fromHistory l (trial hn φ k x) (e k x)) n

theorem witness_iff (hl : 512 ≤ l) (hn : n ≤ 2^l) (φ : Word n → Bool)
    (e : PrefixReplies n l)
    (hc : ∀ k, k ≤ n → ∀ x u, Fits (2^l) (Fintype.card (Small l)) u →
      ∀ c U A, U.card = block l → Legal (prefixQuery hl hn φ k x u c U A) (e k x u c U A)) :
    φ (witness hn φ e) = true ↔ ∃ y, φ y = true := by
  apply scan_exact
  intro k hk x
  exact (history_decides l hl (trial hn φ k x) (e k x) (hc k hk x)).trans (trial_exact hn φ k x)

/-- A single tape suffices simultaneously for all restrictions of this
    verifier. The description map must denote the actual padded queries.
    This is the finite outer search, without any bound on its evaluation time. -/
theorem reliable_search {T R : Type} [Fintype R] [DecidableEq R]
    (hl : 512 ≤ l) (hn : n ≤ 2^l) (φ : Word n → Bool)
    (D : Finset T) (V t : ℕ) (bound : D.card ≤ 2^(V+1))
    (form : T → Word (wires l) → Bits (width (wires l)))
    (tag : ℕ → Word n → Trail (Small l) → ℕ → Finset (Large l) →
      Mat (width (wires l)) (space l) → T)
    (compiled : ∀ k, k ≤ n → ∀ x u, Fits (2^l) (Fintype.card (Small l)) u →
      ∀ c U A, U.card = block l → tag k x u c U A ∈ D ∧
        form (tag k x u c U A) = prefixQuery hl hn φ k x u c U A)
    (run : T → R → Bits (width (wires l)))
    (h : ∀ d ∈ D, 2^(V+t+4) * (univ.filter fun ρ => ¬Legal (form d) (run d ρ)).card
      ≤ Fintype.card R) :
    2^(t+3) * (univ.filter fun ρ : R =>
      ¬(φ (witness hn φ (fun k x u c U A => run (tag k x u c U A) ρ)) = true ↔
        ∃ y, φ y = true)).card ≤ Fintype.card R := by
  let bad := fun d => univ.filter fun ρ => ¬Legal (form d) (run d ρ)
  apply le_trans _ (union_good D bad V (t+2) bound (by
    intro d hd
    rw [show V+(t+2)+2 = V+t+4 by omega]
    exact h d hd))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro ρ hρ
  by_contra hnobad
  apply (mem_filter.mp hρ).2
  apply witness_iff hl
  intro k hk x u hu c U A hU
  obtain ⟨hd,he⟩ := compiled k hk x u hu c U A hU
  rw [← he]
  by_contra hnleg
  exact hnobad (mem_biUnion.mpr ⟨_,hd,mem_filter.mpr ⟨mem_univ ρ,hnleg⟩⟩)

end
end Om
