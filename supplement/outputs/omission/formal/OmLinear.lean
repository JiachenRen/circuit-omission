import OmParity
import OmCoordinates
import OmCensusNet

/- Compile sums of fixed columns selected by bits. Evaluating a binary
   polynomial, restricting it to a block and applying any fixed binary
   matrix are all of this form. -/
namespace Om
open ListSearch Finset SatGrid
noncomputable section
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 1500
set_option linter.unusedSectionVars false
variable {r K d : ℕ} {T : Type} [AddCommGroup T]

def linNet (c : Fin r → Bits K) : Net r K :=
  columns K fun i => parity r id (fun j => c j i)

def linCost (r K : ℕ) := r+1 + K*(r+2 + r*(r+70) + 1)

theorem lin_cost (c : Fin r → Bits K) : cost (linNet c) ≤ linCost r K :=
  columns_bound _ _ (fun _ => parity_cost _ _)

theorem lin_eq (a b : Oracle) (x : Word r) (v : Fin r → T) (f : T →+ Bits K) :
    asBits a b (linNet (fun i => f (v i))) x =
      f (∑ i, if x i then v i else 0) := by
  funext h
  rw [map_sum,sum_apply]
  simp only [asBits,linNet,columns_eq]
  change bitZ _ = _
  rw [parity_eq]
  apply sum_congr rfl
  intro i _
  simp only [id_eq]
  by_cases hxi : x i = true <;> simp [hxi]

def pushMask (A : Mat K d) : Bits d →+ Bits K :=
  ⟨⟨A.mulVec,Matrix.mulVec_zero A⟩,Matrix.mulVec_add A⟩

variable {F : Type} [Field F] [Fintype F] [Module (ZMod 2) F]

def hashNet (r : ℕ) (U : Finset F) (A : Mat K d) : Net r K :=
  linNet (fun i => A.mulVec (packed d (restrictW (piece i) U)))

theorem hash_exact (a b : Oracle) (r : ℕ) (U : Finset F) (A : Mat K d)
    (h : Fintype.card F ^ U.card ≤ 2^d) :
    asBits a b (hashNet r U A) = hashReport d U A := by
  have hb : Fintype.card (BWord U) ≤ 2^d := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact h
  obtain ⟨f,hf⟩ := additive_packed hb
  funext x
  simp only [hashNet,hashReport,hf,block_sum]
  exact lin_eq a b x (fun i => restrictW (piece i) U) ((pushMask A).comp f)

def matchBit (p : Net r 1) (v : ZMod 2) : Net r 1 := if v = 0 then invBit p else p

theorem matchBit_eq (a b : Oracle) (x : Word r) (p : Net r 1) (v : ZMod 2) :
    ev a b (matchBit p v) x 0 = true ↔ bitZ (ev a b p x 0) = v := by
  have eq : ev a b (invBit p) x 0 = !(ev a b p x 0) := by simp [invBit,ev]
  rcases binary_value v with h|h <;> rw [h] <;>
    simp only [matchBit,if_true,one_ne_zero,if_false,eq] <;>
    cases ev a b p x 0 <;> decide

def wordTest (p : Net r K) (z : Bits K) :=
  everyNet (fun i => matchBit (.serial p (col i)) (z i)) (List.finRange K)

theorem word_test (a b : Oracle) (x : Word r) (p : Net r K) (z : Bits K) :
    ev a b (wordTest p z) x 0 = true ↔ asBits a b p x = z := by
  rw [wordTest,every_eq,funext_iff]
  simp only [List.mem_finRange,forall_true_left,matchBit_eq,ev,col,Function.comp_apply]
  rfl

def testCost (K r M : ℕ) := r + 2 + K * (M+K+15+16)

theorem word_cost (p : Net r K) (z : Bits K) (M : ℕ) (hp : cost p ≤ M) :
    cost (wordTest p z) ≤ testCost K r M := by
  have ub (i : Fin K) : cost (matchBit (.serial p (col i)) (z i)) ≤ M+K+15 := by
    rw [matchBit]
    split <;> simp only [invBit,col,cost] <;> omega
  simpa only [wordTest,testCost,List.length_finRange] using every_cost _ _ ub (List.finRange K)

def cellNet (r d : ℕ) (c : Cell F) : Net r 1 :=
  wordTest (linNet (fun i => blockBits d (piece i c.1))) (blockBits d c.2)

theorem cell_eq (a b : Oracle) (x : Word r) (c : Cell F) (h : Fintype.card F ≤ 2^d) :
    ev a b (cellNet r d c) x 0 = true ↔ c ∈ graph F x := by
  obtain ⟨f,hf⟩ := additive_bits h
  have hin : Function.Injective f := by
    intro u v e
    exact blockBits_injective h (by rw [hf,hf,e])
  rw [cellNet,word_test,graph_mem]
  simp only [hf]
  rw [lin_eq a b x (fun i => piece i c.1) f,hin.eq_iff]
  exact iff_of_eq (congrArg (fun z => z = c.2) (code_sum x c.1).symm)

end
end Om
