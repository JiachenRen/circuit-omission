import OmWire
import OmRandomSearch

/- Descriptions for the fixed-length union bound. Count encoded bit strings,
   not functions or interpretations of those strings. A single tape is
   simultaneously valid for all raw circuits after the same substitution. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 1400
variable {r k : ℕ} {R : Type} [Fintype R]

def asBits (a b : Oracle) (C : Net r k) (x : Word r) : Bits k :=
  fun i => if ev a b C x i then 1 else 0

theorem encode_injective {n m} : Function.Injective (fun f : Net n m => encodeNet f) := by
  intro f g h
  have hh : bundle f = bundle g := encoded_inj h
  simpa [bundle] using hh

def badCode (a : Oracle) (r : ℕ) (answer : StreamB → R → Bits k) (s : StreamB) :=
  univ.filter fun ρ => ∃ C : Net r k, baseOnly C ∧ encodeNet C = s ∧
    ¬ Legal (asBits a (fun _ _ => false) C) (answer s ρ)

def Service (a : Oracle) (r V t : ℕ) (answer : StreamB → R → Bits k) :=
  ∀ C : Net r k, baseOnly C → (encodeNet C).length ≤ V →
    2^(V+t+4) * (univ.filter fun ρ =>
      ¬ Legal (asBits a (fun _ _ => false) C) (answer (encodeNet C) ρ)).card ≤ Fintype.card R

theorem code_error {a : Oracle} {V t : ℕ} {answer : StreamB → R → Bits k}
    (h : Service a r V t answer) (s : StreamB) (hs : s ∈ rawWords V) :
    2^(V+t+4) * (badCode a r answer s).card ≤ Fintype.card R := by
  by_cases hx : ∃ C : Net r k, baseOnly C ∧ encodeNet C = s
  · obtain ⟨C,hc,rfl⟩ := hx
    apply le_trans _ (h C hc ((raw_iff ..).mp hs))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro ρ hρ
    obtain ⟨D,_,he,herr⟩ := (mem_filter.mp hρ).2
    have := encode_injective he
    subst D
    exact mem_filter.mpr ⟨mem_univ _,herr⟩
  · have he : badCode a r answer s = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro ρ hρ
      obtain ⟨C,hc,hc',_⟩ := (mem_filter.mp hρ).2
      exact hx ⟨C,hc,hc'⟩
    simp [he]

/-- The prior levels are supplied on actual wires. Correctness on unused
    widths beyond the raw cost cap is immaterial. -/
def implements (a b : Oracle) (S : Macros) (B m : ℕ) :=
  ∀ i, i ≤ 2*B → baseOnly (S i) ∧ cost (S i) ≤ m ∧
    ∀ x, ev a (fun _ _ => false) (S i) x = fun _ => b i x

theorem charge_description (a b : Oracle) (S : Macros) (B m : ℕ)
    (h : implements a b S B m) (C : Net r k) (hc : (encodeNet C).length ≤ B)
    (answer : StreamB → R → Bits k) (ρ : R)
    (bad : ¬ Legal (asBits a b C) (answer (encodeNet (inlineCalls S C)) ρ)) :
    ∃ z ∈ rawWords (expandedCap B m), ρ ∈ badCode a r answer z := by
  have hC := (length_floor C).trans (Nat.mul_le_mul_left 2 hc)
  have hS (i) (hi : i ≤ cost C) := (h i (hi.trans hC)).2.2
  refine ⟨_,expanded_in C S B m hc (fun i hi => (h i hi).2.1),
    mem_filter.mpr ⟨mem_univ _,inlineCalls S C,
      eliminates S C (fun i hi => (h i (hi.trans hC)).1),rfl,?_⟩⟩
  exact fun ok => bad ((preserves_promise a b _ S C hS _).mp ok)

theorem simultaneous_all [DecidableEq R] (a b : Oracle) (S : Macros) (B m t : ℕ) (h : implements a b S B m)
    (answer : StreamB → R → Bits k) (service : Service a r (expandedCap B m) t answer) :
    2^(t+3) * (univ.filter fun ρ : R =>
      ∃ C : Net r k, (encodeNet C).length ≤ B ∧
        ¬ Legal (asBits a b C) (answer (encodeNet (inlineCalls S C)) ρ)).card ≤ Fintype.card R := by
  apply le_trans _ (union_good _ (badCode a r answer) (expandedCap B m) (t+2)
    (raw_bound _).le (by
      intro s hs
      rw [show expandedCap B m + (t+2) + 2 = expandedCap B m + t + 4 by omega]
      exact code_error service s hs))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro ρ hρ
  obtain ⟨C,hc,hbad⟩ := (mem_filter.mp hρ).2
  exact mem_biUnion.mpr (charge_description a b S B m h C hc answer ρ hbad)


/-- The arity, earlier table, expansion and clock may depend on earlier
    coins. No description set or bad-address count is a hypothesis. -/
structure StageImpl (R : Type) [Fintype R] (a : Oracle) (t : ℕ) where
  inputs : ℕ
  prev : Oracle
  S : Macros
  raw : ℕ
  bound : ℕ
  ok : implements a prev S raw bound
  answer : StreamB → R → Bits (width inputs)
  amp : Service a inputs (expandedCap raw bound) t answer

def violates {a : Oracle} {t} (P : StageImpl R a t) (ρ : R) :=
  ∃ C : Net P.inputs (width P.inputs), (encodeNet C).length ≤ P.raw ∧
    ¬ Legal (asBits a P.prev C) (P.answer (encodeNet (inlineCalls P.S C)) ρ)

theorem simultaneous_eight [DecidableEq R] (a : Oracle) (t : ℕ) (P : List R → StageImpl R a t) :
    2^t * (univ.filter fun v : Fin 8 → R =>
      ∃ i, violates (P (priorCoins v i)) (v i)).card ≤ Fintype.card R ^ 8 := by
  let risk (p : List R) := univ.filter (violates (P p))
  have step (p : List R) : 2^(t+3) * (risk p).card ≤ Fintype.card R :=
    simultaneous_all a _ _ _ _ t (P p).ok _ (P p).amp
  have ht := prefix_error risk _ 8 step []
  rw [pow_add,show (2:ℕ)^3 = 8 by decide,mul_comm (2^t),mul_assoc] at ht
  apply le_trans _ (Nat.le_of_mul_le_mul_left ht (by decide))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro v hv
  obtain ⟨i,hi⟩ := (mem_filter.mp hv).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra good
  have hh := tape_ok risk [] v good i
  rw [List.append_nil] at hh
  exact hh (mem_filter.mpr ⟨mem_univ _,hi⟩)

end
end Om
