import OmPathSearch

/- The permutation used to compare the mathematical quantifier with an
   actual register input is proof data. The code on those input wires
   uses only a mixed-radix rank and a range check. -/
namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {e n k j l t : ℕ}
section
variable {X Y : Type} {b N m d : ℕ}

def rankWord (b : ℕ) : Word b ≃ Fin (2^b) := radixArray b finTwoEquiv.symm

def twoDigits : ZMod 2 ≃ Fin 2 := Equiv.refl _

def bitRank (a : ℕ) : Bits a ≃ Fin (2^a) := radixArray a twoDigits

def matrixRank (k a : ℕ) : Mat k a ≃ Fin ((2^a)^k) :=
  Matrix.of.symm.trans (radixArray k (bitRank a))

def tupleRank (k a : ℕ) :
    (Fin (2*(k+1)) → Aff k a) ≃ Fin ((((2^a)^k)*2^k)^(2*(k+1))) :=
  radixArray _ (radixPair (matrixRank k a) (bitRank k))

def takeRank (u : X ≃ Fin N) (B : Word b ≃ Fin m) (w : Word b) : Option X :=
  if h : (B w).val < N then some (u.symm ⟨_,h⟩) else none

def guessRank (u : X ≃ Fin N) (w : Word b) := takeRank u (rankWord b) w

def injectRank (u : X ≃ Fin N) (B : Word b ≃ Fin m) (h : N ≤ m) : X ↪ Word b :=
  u.toEmbedding.trans ((Fin.castLEEmb h).trans B.symm.toEmbedding)

theorem rank_spec (u : X ≃ Fin N) (B : Word b ≃ Fin m) (h : N ≤ m) (w : Word b) (x : X) :
    takeRank u B w = some x ↔ w = injectRank u B h x := by
  change _ ↔ w = B.symm (Fin.castLE h (u x))
  rw [takeRank]
  split
  · rename_i hx
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      rw [u.apply_symm_apply]
      exact (B.symm_apply_apply w).symm
    · intro hw
      apply u.injective
      rw [u.apply_symm_apply]
      apply Fin.ext
      change (B w).val = _
      rw [hw,B.apply_symm_apply]
      rfl
  · rename_i hx
    simp only [reduceCtorEq,false_iff]
    intro hw
    rw [hw,B.apply_symm_apply] at hx
    exact hx (u x).isLt

theorem rank_lengths (u : X ≃ Fin N) (h : N ≤ 2^b) (x : X) :
    guessRank u ((rankWord b).symm (Fin.castLE h (u x))) = some x :=
  (rank_spec u _ h _ x).mpr rfl

theorem input_rename [Fintype X] (u : X ≃ Fin N) (h : N ≤ 2^b) :
    ∃ g : Equiv.Perm (Word b), ∀ w,
      takeRank (Fintype.equivFin X) (Fintype.equivFin (Word b)) (g w) = guessRank u w := by
  have hc : Fintype.card X ≤ Fintype.card (Word b) := by
    rw [Fintype.card_congr u,Fintype.card_congr (rankWord b),Fintype.card_fin,Fintype.card_fin]
    exact h
  let f := injectRank u (rankWord b) h
  let j := injectRank (Fintype.equivFin X) (Fintype.equivFin (Word b)) hc
  let e := f.toEquivRange.symm.trans j.toEquivRange
  let g := Equiv.extendSubtype e
  have eq (x : X) : g (f x) = j x := by
    have hh := e.extendSubtype_apply_of_mem (f x) (show f x ∈ Set.range f from ⟨x,rfl⟩)
    change g (f x) = (e (f.toEquivRange x)).val at hh
    rw [hh]
    simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
    rfl
  refine ⟨g,fun w => ?_⟩
  apply Option.ext
  intro x
  change takeRank (Fintype.equivFin X) (Fintype.equivFin (Word b)) (g w) = some x ↔ guessRank u w = some x
  rw [rank_spec _ _ hc,guessRank,rank_spec _ _ h]
  change g w = j x ↔ w = f x
  rw [←eq,g.injective.eq_iff]



def readGuess (u : X ≃ Fin N) (p : X → Short b d Bool) (w : Word b) :=
  match guessRank u w with
  | some x => p x
  | none => .ret false

theorem direct_quantifier [Fintype X] (u : X ≃ Fin N) (h : N ≤ 2^b)
    (p : X → Short b d Bool) :
    ∃ g : Equiv.Perm (Word b),
    quantify p = .question (fun w => readGuess u p (g.symm w)) := by
  obtain ⟨g,hg⟩ := input_rename u h
  refine ⟨g,?_⟩
  rw [quantify]
  apply congrArg Short.question
  funext w
  rw [readGuess,←hg,g.apply_symm_apply,takeRank]
  dsimp only
  split <;> rfl

theorem matrix_fits {K a : ℕ} (h : K*a ≤ b) : (2^a)^K ≤ 2^b := by
  rw [← pow_mul,mul_comm a]
  exact Nat.pow_le_pow_right (by decide) h

theorem tuple_fits {a k : ℕ} (hr : roomFor a b) (hk : k ≤ a) :
    ((2^a)^k*2^k)^(2*(k+1)) ≤ 2^b := by
  rw [←pow_mul,←pow_add,←pow_mul,mul_comm (a*k+k),mul_comm a k]
  exact Nat.pow_le_pow_right (by decide) (hr k hk).2

theorem pair_fits {q s a m : ℕ} (h : q^m*s^m ≤ 2^a) (hq : 0 < q)
    (hj : j ≤ m) (hr : roomFor a b) : q^j*s^m ≤ 2^b :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq hj)).trans
    (h.trans (Nat.pow_le_pow_right (by decide) (hr a le_rfl).1))

theorem index_fits (hl : 512 ≤ l) :
    let v := 2^(80*l)
    (arity l+1)*((v*v)^(block l-1)*(v/3/2^(16*l)+1)) ≤ 2^guess l := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hi,_⟩ := numeric_budget l hl
  exact hi.trans (Nat.pow_le_pow_right (by decide) ((enough_room l hl) _ le_rfl).1)

end

noncomputable section

/-- To fill a question node of Metered, a driver is allowed to use the
    actual rank parser. The proof-only renaming never occurs in the driver. -/
theorem supply_rank {R : Type} [Fintype R] {a : Oracle} {D A : ℕ}
    (Lo : List R → Layer (resize l) R a t) (hl : 2^512 ≤ l) (v : Fin 8 → R)
    (i : Fin 7) {X : Type} [Fintype X] {N : ℕ} (u : X ≃ Fin N)
    (h : N ≤ 2^guess l) (p : X → Short (guess l) i.val Bool)
    (m : Engine (e + guess l)) (x : Word e)
    (hw : Within (Lo (priorCoins v i.succ)) m (room l D A i.val))
    (c : Word (guess l) → ℕ)
    (he : ∀ w, Metered Lo hl v D A (readGuess u p w)
      (execute a (Lo (priorCoins v i.succ)).prev m (Fin.append x w)) (c w)) :
    Metered Lo hl v D A (quantify p)
      (scriptedTest (Lo (priorCoins v i.succ)) m hl x (v i.succ))
      (A+innerBill (Lo (priorCoins v i.succ)) m hl x (v i.succ) D (room l D A i.val)) := by
  obtain ⟨g,hg⟩ := direct_quantifier u h p
  rw [hg,Metered]
  refine ⟨i.isLt,e,m,x,g,c,hw,?_,rfl,rfl⟩
  intro w
  rw [g.symm_apply_apply]
  exact he w

end
end Om
