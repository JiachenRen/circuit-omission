import Mathlib.Computability.Primrec

/- A total interpreter indexed by syntax depth. The depth bounds parsing,
   never evaluation time. Primitive recursion runs on the actual argument. -/
namespace Om
open Nat
section
set_option maxHeartbeats 1350000
set_option maxRecDepth 1450

def iterateQ (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => f z
  | i+1 => g (pair z (pair i (iterateQ f g z i)))

theorem iterate_eq (f g : ℕ → ℕ) (z n : ℕ) :
    iterateQ f g z n = Nat.rec (motive := fun _ => ℕ) (f z)
      (fun i u => g (pair z (pair i u))) n := by
  induction n with
  | zero => rfl
  | succ i ih => simp only [iterateQ,ih]

def readProgram : ℕ → ℕ → ℕ → ℕ
  | 0,_ => fun _ => 0
  | m+1,c =>
    let f := readProgram m c.unpair.2.unpair.1
    let g := readProgram m c.unpair.2.unpair.2
    match c.unpair.1 with
    | 0 => fun _ => 0
    | 1 => Nat.succ
    | 2 => fun n => n.unpair.1
    | 3 => fun n => n.unpair.2
    | 4 => fun n => pair (f n) (g n)
    | 5 => fun n => f (g n)
    | _ => Nat.unpaired (iterateQ f g)

theorem program_codes {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ k c, ∀ m, k ≤ m → readProgram m c = f := by
  induction hf with
  | zero => exact ⟨1,pair 0 0,fun m h => by cases m with
    | zero => omega
    | succ m => simp only [readProgram,unpair_pair]⟩
  | succ => exact ⟨1,pair 1 0,fun m h => by cases m with
    | zero => omega
    | succ m => simp only [readProgram,unpair_pair]⟩
  | left => exact ⟨1,pair 2 0,fun m h => by cases m with
    | zero => omega
    | succ m => simp only [readProgram,unpair_pair]⟩
  | right => exact ⟨1,pair 3 0,fun m h => by cases m with
    | zero => omega
    | succ m => simp only [readProgram,unpair_pair]⟩
  | pair _ _ ih jh =>
    obtain ⟨k,c,h⟩ := ih
    obtain ⟨l,d,t⟩ := jh
    refine ⟨max k l + 1,pair 4 (pair c d),?_⟩
    rintro (_|m) hm
    · omega
    · simp only [readProgram,unpair_pair,h m (by omega),t m (by omega)]
  | comp _ _ ih jh =>
    obtain ⟨k,c,h⟩ := ih
    obtain ⟨l,d,t⟩ := jh
    refine ⟨max k l + 1,pair 5 (pair c d),?_⟩
    rintro (_|m) hm
    · omega
    · simp only [readProgram,unpair_pair,h m (by omega),t m (by omega)]
  | prec _ _ ih jh =>
    obtain ⟨k,c,h⟩ := ih
    obtain ⟨l,d,t⟩ := jh
    refine ⟨max k l + 1,pair 6 (pair c d),?_⟩
    rintro (_|m) hm
    · omega
    · simp only [readProgram,unpair_pair,h m (by omega),t m (by omega)]
      funext i
      exact iterate_eq _ _ _ _


theorem program_is_prim (m c : ℕ) : Nat.Primrec (readProgram m c) := by
  induction m generalizing c with
  | zero => exact .zero
  | succ m ih =>
    rw [readProgram]
    have f := ih c.unpair.2.unpair.1
    have g := ih c.unpair.2.unpair.2
    split
    · exact .zero
    · exact .succ
    · exact .left
    · exact .right
    · exact .pair f g
    · exact .comp f g
    · apply (Nat.Primrec.prec f g).of_eq
      intro n
      exact (iterate_eq _ _ _ _).symm

end
end Om
