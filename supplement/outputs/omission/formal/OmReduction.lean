import OmCensus
import OmRandom
import OmBlackBox
import Nesting

/- The complete finite search. Histories stand for conjunctions of group tests.
   The legality premise concerns the actual padded functions at each stage.
   It imposes no consistency across distinct syntactic descriptions. -/
namespace Om
open SatGrid ListSearch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option linter.unusedSectionVars false

variable {G F : Type} [Field G] [Fintype G] [Field F] [Fintype F] [DecidableEq F]
variable {n j r K : ℕ} {I : Type} [Fintype I] [DecidableEq I] [CountCode I]

noncomputable local instance gridEq : DecidableEq (Cell G) := Classical.typeDecidableEq _

def counts (h : ℕ) (D : Finset (Word n) → I → Record (Cell G) n)
    (W : Finset (Word n)) (H : Finset (Cell G)) (R : Finset I) (u : Cell G) : ℝ :=
  estimate (label h) (R.filter fun i => u ∈ (D W i).1 \ H)

theorem counts_approx (h : ℕ) (D : Finset (Word n) → I → Record (Cell G) n)
    (hi : Fintype.card I ≤ 2^h) (W : Finset (Word n)) (H : Finset (Cell G)) :
    Approx (fun i => (D W i).1) H (counts h D W H) := by
  intro R u
  refine ⟨?_,estimate_le _ _⟩
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<256),mul_comm]
  exact estimate_ge _ (label_injective hi) _

abbrev Codes (j m s : ℕ) (F : Type) [Fintype F] := Index j m (Fintype.card F / 3 / s) F

theorem code_size (j m s : ℕ) (F : Type) [Fintype F] :
    Fintype.card (Codes j m s F) =
    (j+1)*((Fintype.card F * Fintype.card F)^(m-1)*(Fintype.card F / 3 / s + 1)) := by
  simp [Codes,Index,Fintype.card_prod,Fintype.card_fun]

def decideBatch (s m K b a h : ℕ) (ord : Fin j ≃ Labels G n)
    (e : Finset (Word n) → ℕ → Finset F → Mat K b → Bits K)
    (φ : Word n → Bool) : Bool :=
  let D := table s m K b a ord e
  gridRun G φ D (counts h D) (Fintype.card G / (2*n^2))
    (univ.filter fun x => φ x = true) ∅

/-- No oracle giving the correct count, true answer vector, weights, list,
    correct index, or a hitting set occurs among the hypotheses. -/
theorem finite_reduction (s m K b a h : ℕ) (ord : Fin j ≃ Labels G n) (L : Slot j n ↪ Fin r)
    (e : Finset (Word n) → ℕ → Finset F → Mat K b → Bits K)
    (legal : ∀ W c U A, U.card = m →
      Legal (query L (batch ord W) c (hashReport b U A)) (e W c U A))
    (hs : 4096 ≤ s) (hj : j ≤ s) (hq : s^5 ≤ Fintype.card F) (hm : m = 8192*(K+7))
    (hmq : 4*m ≤ Fintype.card F) (hb : Fintype.card F ^ m ≤ 2^b)
    (ha : Fintype.card F ^ m * s ^ m ≤ 2^a)
    (hn : 2 ≤ n) (hg : 64*n^5 ≤ Fintype.card G)
    (hi : (j+1)*((Fintype.card F * Fintype.card F)^(m-1)*(Fintype.card F / 3 / s + 1)) ≤ 2^h)
    (hh : h < n/1024) (φ : Word n → Bool) :
    decideBatch s m K b a h ord e φ = true ↔ ∃ x, φ x = true := by
  have cap : Fintype.card (Codes j m s F) ≤ 2^h := (code_size j m s F).trans_le hi
  let D := table s m K b a ord e
  rw [decideBatch]
  exact ⟨gridRun_sound G φ D (counts h D) _ _ _,gridRun_complete G φ D (counts h D) hn hg
    (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hh))
    (table_complete s m K b a ord L e legal hs hj hq hm hmq hb ha)
    (counts_approx h D cap)⟩

/-- Two image tests choose among three distinct words by returning the third as default. -/
def three (hit : Bits K → Bool) (u v w : Bits K) :=
  if hit u then (if hit v then w else v) else u

theorem converse (C : Word r → Bits K) (hit : Bits K → Bool)
    (hh : ∀ y, hit y = true ↔ ∃ x, C x = y) (u v w : Bits K)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) : Legal C (three hit u v w) := by
  have hm (y) : hit y = true ↔ y ∈ univ.image C := by simpa [mem_image] using hh y
  intro small
  rw [three]
  split
  · rename_i a
    split
    · rename_i b
      intro c
      have sub : ({u,v,w} : Finset (Bits K)) ⊆ univ.image C := by
        simpa [insert_subset_iff] using And.intro ((hm _).mp a) (And.intro ((hm _).mp b) c)
      have ht := (card_le_card sub).trans small
      simp [huv,huw,hvw] at ht
    · exact mt (hm _).mpr ‹_›
  · exact mt (hm _).mpr ‹_›

theorem uniform_error (C : Word r → Bits K) (h : (univ.image C).card ≤ 2) :
    (univ.filter fun y => ¬ Legal C y).card ≤ 2 := by
  apply le_trans _ h
  apply card_le_card
  intro y hy
  by_contra hn
  exact (mem_filter.mp hy).2 (fun _ => hn)

end
end Om
