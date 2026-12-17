import OmUniform

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

def chipWidth (n l : ℕ) := rackSize n l + laneCount l + 3
def chipBudget (n l : ℕ) := clockCost l (chipWidth n l) 2
def chipLength (n l : ℕ) := descCap (chipBudget n l)

theorem exact_dimensions (n l : ℕ) :
    (verifierCPU n l).width = chipWidth n l ∧ (verifierCPU n l).ticks = 2 :=
  ⟨rfl, rfl⟩

theorem uniform_dimensions (α : Alphabet l) (hl : 512 ≤ l) (x : Boundary n)
    {d : ℕ} (q : Ticket l d) :
    cost (verifierNet α hl x q) ≤ chipBudget n l ∧
    (encodeNet (verifierNet α hl x q)).length ≤ chipLength n l := by
  have h : cost (verifierNet α hl x q) ≤ chipBudget n l :=
    short_clock_size l (specialize (verifierCPU n l) (packQuery α hl x q))
  exact ⟨h,(sizeB _).1.trans (cap_up h)⟩

variable {L N : ℕ → ℕ}
theorem record_bounds (hl : ∀ i, 512 ≤ L i) (hn : Poly (fun i => 2^L i)) :
    Poly (fun i => packetBits (L i)) ∧ Poly (fun i => laneCount (L i)) := by
  have hu : Poly L := Poly.bound (fun i => below_power _) hn
  have hq : Poly (fun i => Fintype.card (Small (L i))) := by
    simp only [small_size,pow_add,mul_comm 5 (L _),pow_mul]
    exact Poly.times (poly_power _ hn 5) (Poly.const _)
  have hg : Poly (fun i => Fintype.card (Large (L i))) := by
    simp only [large_size _ (hl _),mul_comm 80 (L _),pow_mul]
    exact poly_power _ hn 80
  have hc : Poly (fun i => Fintype.card (Board (L i))) := by
    simp only [Board,Cell,Fintype.card_prod]
    exact Poly.times hq hq
  have ha : Poly (fun i => arity (L i)) := by
    have hs := hq
    simp only [small_size] at hs
    exact Poly.times (Poly.times hs hs) (Poly.plus hn (Poly.const 1))
  have hs : Poly (fun i => space (L i)) := Poly.times (Poly.const _) (poly_power _ hu 3)
  have hw : Poly (fun i => guess (L i)) := Poly.times (Poly.const _) (poly_power _ hu 9)
  have hp : Poly (fun i => wires (L i)) := by
    simp only [wires,mul_comm 60 (L _),pow_mul]; exact poly_power _ hn 60
  have hv := poly_width hp
  constructor
  · simp only [packetBits,pastBits]
    repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const
  · simp only [laneCount,Socket,Degree,Pick,Fintype.card_sum,Fintype.card_prod,
      Fintype.card_option,Fintype.card_unit,Fintype.card_fin]
    repeat' first | assumption | apply Poly.plus | apply Poly.times | apply Poly.const

theorem width_poly (hl : ∀ i, 512 ≤ L i) (hn : Poly (fun i => 2^L i)) (hs : Poly N) :
    Poly (fun i => chipWidth (N i) (L i)) := by
  obtain ⟨hp,hc⟩ := record_bounds hl hn
  have hg := Poly.bound (fun i => shrink_once (L i)) (resize_poly hl hn)
  simp only [chipWidth,rackSize,envSize]
  repeat' first | assumption | apply Poly.plus | apply Poly.const

theorem description_poly (hl : ∀ i, 512 ≤ L i) (hn : Poly (fun i => 2^L i)) (hs : Poly N) :
    Poly (fun i => chipLength (N i) (L i)) := by
  have hc := poly_clock hl hn (width_poly hl hn hs) (Poly.const 2)
  exact Poly.plus (poly_power _ hc 2) (Poly.times (Poly.const 8) hc)

theorem single_length :
    ∃ P : ℕ → ℕ, Poly P ∧ ∀ n, let l := paddedLog n
      ∀ hl : 512 ≤ l, ∀ (α : Alphabet l) (x : Boundary n) {d : ℕ} (q : Ticket l d),
      (encodeNet (verifierNet α hl x q)).length ≤ P n := by
  let L := fun n => max 512 (paddedLog n)
  have hp : Poly (fun i => 2^L i) := by
    apply Poly.bound _ (Poly.plus (Poly.const (2^512)) pad_poly)
    intro i
    dsimp only [L]
    rcases le_total 512 (paddedLog i) with h|h
    · rw [max_eq_right h]; exact Nat.le_add_left ..
    · rw [max_eq_left h]; exact Nat.le_add_right ..
  refine ⟨fun n => chipLength n (L n),description_poly (L := L)
    (fun i => le_max_left ..) hp Poly.input,?_⟩
  intro n l hl α x d q
  have he : L n = l := max_eq_right hl
  dsimp only
  rw [he]
  exact (uniform_dimensions α hl x q).2

end
end Om
