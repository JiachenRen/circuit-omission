import OmRoute

/- PUB78. A concrete self-delimiting encoding. Descriptions can be parsed
   with fuel equal to the supplied length. An exact re-encoding check
   rejects truncated words, missing separators, padding and bad arities. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 1600

abbrev StreamB := List Bool
structure Bundle where
  n : ℕ
  k : ℕ
  C : Net n k

def bundle {n k} (f : Net n k) := Bundle.mk n k f
def unary (n : ℕ) : StreamB := List.replicate n true ++ [false]
def readNatB : StreamB → ℕ × StreamB
  | [] => (0,[])
  | false::s => (0,s)
  | true::s => let r := readNatB s; (r.1+1,r.2)

theorem readNatB_ok (n : ℕ) (s : StreamB) : readNatB (unary n ++ s) = (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readNatB (true::(unary n ++ s)) = _
    rw [readNatB,ih]

variable {X : Type}

def packV (enc : X → StreamB) : {k : ℕ} → (Fin k → X) → StreamB
  | 0,_ => []
  | k+1,v => enc (v 0) ++ packV enc (k := k) (fun i => v i.succ)

def unpackV (dec : StreamB → Option (X × StreamB)) :
    (k : ℕ) → StreamB → Option ((Fin k → X) × StreamB)
  | 0,s => some (Fin.elim0,s)
  | k+1,s => do
    let (x,t) ← dec s
    let (v,r) ← unpackV dec k t
    return (Fin.cons x v,r)

theorem unpackV_ok (enc : X → StreamB) (dec : StreamB → Option (X × StreamB))
    (h : ∀ x s, dec (enc x ++ s) = some (x,s))
    {k} (v : Fin k → X) (s : StreamB) : unpackV dec k (packV enc v ++ s) = some (v,s) := by
  induction k with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → X) = v := funext fun i => Fin.elim0 i
    rw [packV,unpackV,e]
    rfl
  | succ k ih =>
    have e : Fin.cons (v 0) (fun i => v i.succ) = v := by
      funext i
      exact Fin.cases (by simp) (fun j => by simp) i
    rw [packV,List.append_assoc,unpackV,h]
    simp only [Option.bind_eq_bind,Option.bind,ih,pure,Option.pure_def,e]

theorem packV_bound (enc : X → StreamB) (m : ℕ) (h : ∀ x, (enc x).length ≤ m)
    {k} (v : Fin k → X) : (packV enc v).length ≤ k*m := by
  induction k with
  | zero => simp [packV]
  | succ k ih =>
    rw [packV,List.length_append,add_mul,one_mul,add_comm (k*m)]
    exact Nat.add_le_add (h _) (ih _)

def readFinB (n : ℕ) (s : StreamB) : Option (Fin n × StreamB) :=
  let (a,r) := readNatB s
  if h : a < n then some (⟨a,h⟩,r) else none

def readBitB : StreamB → Option (Bool × StreamB)
  | [] => none
  | a::s => some (a,s)

def encodeNet {n k : ℕ} : Net n k → StreamB
  | .wires p => unary 0 ++ unary n ++ unary k ++ packV (fun i => unary i.val) p
  | .constant v => unary 1 ++ unary n ++ unary k ++ packV (fun x => [x]) v
  | .nand => unary 2
  | .base i => unary 3 ++ unary i
  | .ask i => unary 4 ++ unary i
  | .serial f g => unary 5 ++ encodeNet f ++ encodeNet g
  | .pair f g => unary 6 ++ encodeNet f ++ encodeNet g

def combineB (parallel : Bool) (f g : Bundle) : Option Bundle :=
  if parallel then
    if h : g.n = f.n then some (bundle (.pair f.C (h ▸ g.C))) else none
  else
    if h : g.n = f.k then some (bundle (.serial f.C (h ▸ g.C))) else none

def parseB : ℕ → StreamB → Option (Bundle × StreamB)
  | 0,_ => none
  | d+1,s =>
    let (t,s) := readNatB s
    match t with
    | 0 => do
      let (n,s) := readNatB s
      let (k,s) := readNatB s
      let (p,r) ← unpackV (readFinB n) k s
      return (bundle (.wires p),r)
    | 1 => do
      let (n,s) := readNatB s
      let (k,s) := readNatB s
      let (v,r) ← unpackV readBitB k s
      return (bundle (n := n) (.constant v),r)
    | 2 => some (bundle .nand,s)
    | 3 => let (n,r) := readNatB s; some (bundle (.base n),r)
    | 4 => let (n,r) := readNatB s; some (bundle (.ask n),r)
    | 5 | 6 => do
      let (f,r) ← parseB d s
      let (g,r) ← parseB d r
      let C ← combineB (t == 6) f g
      return (C,r)
    | _ => none


theorem readFinB_ok {n} (i : Fin n) (s : StreamB) : readFinB n (unary i.val ++ s) = some (i,s) := by
  simp [readFinB,readNatB_ok]

theorem sizeB {n k} (f : Net n k) :
    (encodeNet f).length ≤ (cost f)^2 + 8*cost f ∧ 0 < (encodeNet f).length := by
  have h (i : ℕ) : (unary i).length = i+1 := by simp [unary]
  induction f with
  | wires p =>
    rename_i u v
    have hp := packV_bound (fun i : Fin u => unary i.val) u (fun i => by rw [h]; exact i.isLt) p
    simp only [encodeNet,cost,List.length_append,h]
    constructor <;> nlinarith
  | constant v =>
    have hv := packV_bound (fun x : Bool => [x]) 1 (by simp) v
    simp only [encodeNet,cost,List.length_append,h]
    constructor <;> nlinarith
  | serial f g ih jh | pair f g ih jh =>
    simp only [encodeNet,cost,List.length_append,h]
    constructor <;> nlinarith [ih.1,jh.1]
  | _ => simp only [encodeNet,cost,List.length_append,h]; constructor <;> nlinarith


theorem parse_ok {n k} (f : Net n k) (s : StreamB) (d : ℕ) (hd : (encodeNet f).length ≤ d) :
    parseB d (encodeNet f ++ s) = some (bundle f,s) := by
  have h (i : ℕ) : (unary i).length = i+1 := by simp [unary]
  induction f generalizing d s with
  | wires p =>
    rename_i n k
    cases d with
    | zero => have := (sizeB (.wires p)).2; omega
    | succ d =>
      have hp := unpackV_ok (fun i : Fin n => unary i.val) (readFinB n) readFinB_ok p s
      simp only [encodeNet,List.append_assoc]
      rw [parseB,readNatB_ok]
      dsimp only
      rw [readNatB_ok]
      dsimp only
      rw [readNatB_ok]
      dsimp only
      rw [hp]
      rfl
  | constant v =>
    rename_i n k
    cases d with
    | zero => simp [encodeNet,unary] at hd
    | succ d =>
      have hv := unpackV_ok (fun x : Bool => [x]) readBitB (fun _ _ => rfl) v s
      simp only [encodeNet,List.append_assoc]
      rw [parseB,readNatB_ok]
      dsimp only
      rw [readNatB_ok]
      dsimp only
      rw [readNatB_ok]
      dsimp only
      rw [hv]
      rfl
  | serial f g ih jh | pair f g ih jh =>
    simp only [encodeNet,List.length_append,h] at hd
    cases d with
    | zero => omega
    | succ d =>
      rw [parseB,encodeNet]
      simp only [List.append_assoc,readNatB_ok,ih (encodeNet g ++ s) d (by omega),
        jh s d (by omega),Option.bind_eq_bind,Option.bind,pure,Option.pure_def]
      simp [combineB,bundle]
  | _ =>
    simp only [encodeNet,List.length_append,h] at hd
    cases d with
    | zero => omega
    | succ d => simp only [encodeNet,List.append_assoc]; rw [parseB,readNatB_ok] <;> simp [readNatB_ok,bundle] <;> rw [readNatB_ok]


def decodeNet (s : StreamB) : Option Bundle := do
  let (p,r) ← parseB s.length s
  if r.isEmpty && decide (encodeNet p.C = s) then some p else none

theorem decode_ok {n k} (C : Net n k) : decodeNet (encodeNet C) = some (bundle C) := by
  have h := parse_ok C [] _ le_rfl
  rw [List.append_nil] at h
  simp [decodeNet,h,bundle]

theorem decode_iff (s : StreamB) (p : Bundle) :
    decodeNet s = some p ↔ s = encodeNet p.C := by
  constructor
  · intro h
    rw [decodeNet] at h
    cases he : parseB s.length s with
    | none => simp [he] at h
    | some x =>
      rcases x with ⟨c,r⟩
      simp [he] at h
      obtain ⟨⟨_,hc⟩,rfl⟩ := h
      exact hc.symm
  · rintro rfl
    exact decode_ok p.C

theorem encoded_inj : Function.Injective (fun p : Bundle => encodeNet p.C) := by
  intro p q h
  exact Option.some.inj ((decode_ok p.C).symm.trans ((congrArg decodeNet h).trans (decode_ok q.C)))

theorem length_floor {n k} (f : Net n k) : cost f ≤ 2 * (encodeNet f).length := by
  have h (i : ℕ) : (unary i).length = i+1 := by simp [unary]
  induction f <;> simp only [cost,encodeNet,List.length_append,h] <;> omega

def rawWords (b : ℕ) : Finset StreamB :=
  (Finset.range (b+1)).biUnion fun i =>
    (Finset.univ : Finset (Word i)).image List.ofFn

theorem raw_bound (b : ℕ) : (rawWords b).card < 2^(b+1) := by
  apply Finset.card_biUnion_le.trans_lt
  apply lt_of_le_of_lt (b := ∑ i ∈ Finset.range (b+1), 2^i)
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.card_image_le.trans
    simp [Word,Fintype.card_fun]
  · induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_range_succ,pow_succ 2 (b+1)]
      omega

theorem raw_iff (b : ℕ) (s : StreamB) : s ∈ rawWords b ↔ s.length ≤ b := by
  constructor
  · intro h
    obtain ⟨i,hi,hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · intro h
    exact Finset.mem_biUnion.mpr ⟨s.length,Finset.mem_range.mpr (Nat.lt_succ_of_le h),
      Finset.mem_image.mpr ⟨s.get,Finset.mem_univ _,List.ofFn_get s⟩⟩


def descCap (c : ℕ) := c^2 + 8*c
def expandedCap (b s : ℕ) := descCap (2*b*(s+1))

theorem expanded_in {n k} (f : Net n k) (S : Macros) (b s : ℕ)
    (hf : (encodeNet f).length ≤ b) (hs : ∀ i, i ≤ 2*b → cost (S i) ≤ s) :
    encodeNet (inlineCalls S f) ∈ rawWords (expandedCap b s) := by
  have hc := (length_floor f).trans (Nat.mul_le_mul_left 2 hf)
  have hi := (inline_cost S f s (fun i h => hs i (h.trans hc))).trans (Nat.mul_le_mul_right _ hc)
  apply (raw_iff ..).mpr
  exact (sizeB _).1.trans (Nat.add_le_add (Nat.pow_le_pow_left hi 2) (Nat.mul_le_mul_left 8 hi))

theorem expanded_poly (b s : ℕ → ℕ) (hb : Poly b) (hs : Poly s) :
    Poly (fun n => expandedCap (b n) (s n)) := by
  have hc := Poly.times (Poly.times (Poly.const 2) hb) (Poly.plus hs (Poly.const 1))
  simp only [expandedCap,descCap,sq]
  exact Poly.plus (Poly.times hc hc) (Poly.times (Poly.const 8) hc)

end
end Om
