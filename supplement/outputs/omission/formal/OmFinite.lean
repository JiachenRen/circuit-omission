import OmFootprint
import OmWire

/- Effective enumeration of tape locations and legal-query descriptions.
   No order on the semantic functions is needed. -/
namespace Om
open ListSearch Finset
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1600

def strings : ℕ → List StreamB
  | 0 => [[]]
  | n+1 =>
    let v := strings n
    [] :: (v.map (false :: ·) ++ v.map (true :: ·))

theorem strings_iff (k : ℕ) (s : StreamB) : s ∈ strings k ↔ s.length ≤ k := by
  induction k generalizing s with
  | zero => simp [strings]
  | succ k ih =>
    cases s with
    | nil => simp [strings]
    | cons x s => cases x <;> simp [strings,ih]

def baseTest {n k} : Net n k → Bool
  | .ask _ => false
  | .serial f g | .pair f g => baseTest f && baseTest g
  | _ => true

theorem base_iff {n k} (C : Net n k) : baseTest C = true ↔ baseOnly C := by
  induction C with
  | serial f g ih jh | pair f g ih jh =>
    change (baseTest f && baseTest g) = true ↔ baseOnly f ∧ baseOnly g
    rw [Bool.and_eq_true,ih,jh]
  | ask => exact ⟨fun h => Bool.noConfusion h,fun h => False.elim h⟩
  | _ => exact ⟨fun _ => trivial,fun _ => rfl⟩

def restrictD (x : Bundle) : Option Description :=
  if h : x.k = width x.n then
    let C := h ▸ x.C
    if he : baseTest C then some ⟨x.n,C,(base_iff C).mp he⟩ else none
  else none

def readD (s : StreamB) := (decodeNet s).bind restrictD

theorem readD_ok (c : Description) : readD (encodeNet c.net) = some c := by
  cases c with
  | mk r f h =>
    simp [readD,decode_ok,restrictD,bundle,(base_iff f).mpr h]

def allD (k : ℕ) :=
  ((strings (descCap k)).filterMap readD).filter fun c => decide (cost c.net ≤ k)

theorem allD_iff (k : ℕ) (c : Description) : c ∈ allD k ↔ sizeD c ≤ k := by
  rw [allD,List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  apply List.mem_filterMap.mpr
  exact ⟨_,(strings_iff ..).mpr ((sizeB c.net).1.trans
    (Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.mul_le_mul_left 8 h))),readD_ok c⟩

instance descDec : DecidableEq Description := fun c d =>
  if h : encodeNet c.net = encodeNet d.net then
    isTrue (Option.some.inj ((readD_ok c).symm.trans ((congrArg readD h).trans (readD_ok d))))
  else isFalse fun e => h (e ▸ rfl)

def asPoint (s : StreamB) : Point := ⟨s.length,s.get⟩
def allP (k : ℕ) := (strings k).map asPoint

theorem allP_iff (k : ℕ) (p : Point) : p ∈ allP k ↔ p.1 ≤ k := by
  rw [allP,List.mem_map]
  constructor
  · rintro ⟨s,h,rfl⟩
    exact (strings_iff ..).mp h
  · rcases p with ⟨n,x⟩
    intro h
    refine ⟨List.ofFn x,by rw [strings_iff,List.length_ofFn]; exact h,?_⟩
    apply Sigma.ext (List.length_ofFn ..)
    have hlen : (List.ofFn x).length = n := List.length_ofFn ..
    have aux (w : List Bool) (hw : w.length = n) (f : Word n)
        (he : ∀ i : Fin w.length, w.get i = f (Fin.cast hw i)) : HEq w.get f := by
      subst n
      exact heq_of_eq (funext he)
    apply aux _ hlen
    intro i
    simp
    rfl

def validD (a : Tape) (c : Description) (y : Bits (width c.r)) : Bool :=
  let v := univ.image (fun x : Word c.r => fun i =>
    if ev (fun l t => a ⟨l,t⟩) (fun _ _ => false) c.net x i then (1 : ZMod 2) else 0)
  decide (v.card ≤ 2 → y ∉ v)

theorem valid_iff (a : Tape) (c : Description) (y : Bits (width c.r)) :
    validD a c y = true ↔ Legal (valueD a c) y := by
  rw [validD,decide_eq_true_eq]
  rfl

end
end Om
