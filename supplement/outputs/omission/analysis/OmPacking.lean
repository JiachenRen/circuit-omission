import OmLayout

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section

/- A single rectangular frame for all seven levels. In the small
   polynomial domains one-hot masks suffice. On the large domains
   (words on a block, affine maps, bins) use the rank encoders. -/
abbrev SmallWord (l : ℕ) := Word (guess l)
abbrev Packet (l : ℕ) :=
  Past l × Fin (arity l+1) × Finset (Large l) × SmallWord l ×
  Folder l × Board l × Degree l × SmallWord l × SmallWord l × Fin 3

def packetBits (l : ℕ) := pastBits l + ((arity l+1) + (Fintype.card (Large l) + (guess l +
  (Fintype.card (Board l) + (Fintype.card (Board l) + ((space l+1) + (guess l + (guess l + 3))))))))

def packetLayout (α : Alphabet l) : Layout (Packet l) (packetBits l) :=
  let W := literalLayout (guess l)
  let F := Layout.byRank (boardOrder l) (below_power _) (0,0)
  (pastLayout l).pair ((addressLayout (arity l)).pair ((maskLayout α.field).pair
    (W.pair ((boardCode l).pair (F.pair ((addressLayout (space l)).pair
      (W.pair (W.pair (addressLayout 2)))))))))

def emptyGuess (l : ℕ) : SmallWord l := fun _ => false

def mapLayout (hl : 512 ≤ l) (k : Degree l) : Layout (Draws k) (guess l) :=
  Layout.byRank (tupleRank k.val (space l))
    (tuple_fits (enough_room _ hl) (Nat.le_of_lt_succ k.isLt)) (fun _ => (0,0))

def binLayout (hl : 512 ≤ l) (k : Degree l) : Layout (Bits k.val) (guess l) :=
  Layout.byRank (bitRank k.val)
    (Nat.pow_le_pow_right (by decide) ((enough_room _ hl) k.val (Nat.le_of_lt_succ k.isLt)).1) 0

def blankPatch (h : Past l) (c : Fin (arity l+1)) (U : Finset (Large l))
    (hu : U.card ≤ block l) : Patch l := ⟨h,c,U,hu,fun _ => 0⟩

def pointLayout (α : Alphabet l) (hl : 512 ≤ l) (p : Patch l) :
    Layout (ScalePoint p.U) (guess l) :=
  Layout.byRank (pointCode α p) (room_point hl p) ((fun _ => 0),⟨0,by positivity⟩)

def storePatch (α : Alphabet l) (hl : 512 ≤ l) (p : Patch l) : SmallWord l :=
  (pointLayout α hl (blankPatch p.h p.c p.U p.limit)).put (p.v,⟨0,by positivity⟩)

def fetchPatch (α : Alphabet l) (hl : 512 ≤ l) (h : Past l) (c : Fin (arity l+1))
    (U : Finset (Large l)) (z : SmallWord l) : Option (Patch l) :=
  if hu : U.card ≤ block l then
    some ⟨h,c,U,hu,((pointLayout α hl (blankPatch h c U hu)).get z).1⟩
  else none

theorem recover_patch (α : Alphabet l) (hl : 512 ≤ l) (p : Patch l) :
    fetchPatch α hl p.h p.c p.U (storePatch α hl p) = some p := by
  rw [fetchPatch,dif_pos p.limit,storePatch,Layout.back]

def fillPatch (α : Alphabet l) (hl : 512 ≤ l) (p : Patch l)
    (k : Degree l) (z y : SmallWord l) : Packet l :=
  (p.h,p.c,p.U,storePatch α hl p,∅,(0,0),k,z,y,0)

def fillFocus (p : Focus l) (k : Degree l) (z y : SmallWord l) (label : Fin 3) : Packet l :=
  (p.h,0,∅,emptyGuess l,p.spent,p.u,k,z,y,label)

def marshal (α : Alphabet l) (hl : 512 ≤ l) : {d : ℕ} → Ticket l d → Packet l
  | _,.denied p => fillPatch α hl p 0 (emptyGuess l) (emptyGuess l)
  | _,.weight p k f y => fillPatch α hl p k
      ((mapLayout hl k).put (fun _ => f)) ((binLayout hl k).put y)
  | _,.lost p k f => fillPatch α hl p k ((mapLayout hl k).put f) (emptyGuess l)
  | _,.tests p k => fillPatch α hl p k (emptyGuess l) (emptyGuess l)
  | _,.inspect h .candidate => fillFocus ⟨h,∅,(0,0)⟩ 0 (emptyGuess l) (emptyGuess l) 0
  | _,.inspect h (.alive b) => fillFocus ⟨h,b,(0,0)⟩ 0 (emptyGuess l) (emptyGuess l) 1
  | _,.inspect h (.hit b u k f y) => fillFocus ⟨h,b,u⟩ k
      ((mapLayout hl k).put (fun _ => f)) ((binLayout hl k).put y) 2
  | _,.gap p k f => fillFocus p k ((mapLayout hl k).put f) (emptyGuess l) 0
  | _,.family p k => fillFocus p k (emptyGuess l) (emptyGuess l) 0

def unmarshal (α : Alphabet l) (hl : 512 ≤ l) (d : ℕ) (frame : Packet l) : Option (Ticket l d) :=
  let (h,c,U,z,b,u,k,m,y,tag) := frame
  match d with
  | 0 => (fetchPatch α hl h c U z).map Ticket.denied
  | 1 => (fetchPatch α hl h c U z).map fun p =>
      .weight p k ((mapLayout hl k).get m 0) ((binLayout hl k).get y)
  | 2 => (fetchPatch α hl h c U z).map fun p => .lost p k ((mapLayout hl k).get m)
  | 3 => (fetchPatch α hl h c U z).map fun p => .tests p k
  | 4 => some (.inspect h (if tag = 0 then .candidate else if tag = 1 then .alive b
      else .hit b u k ((mapLayout hl k).get m 0) ((binLayout hl k).get y)))
  | 5 => some (.gap ⟨h,b,u⟩ k ((mapLayout hl k).get m))
  | 6 => some (.family ⟨h,b,u⟩ k)
  | _ => none

theorem marshal_ok (α : Alphabet l) (hl : 512 ≤ l) {d : ℕ} (q : Ticket l d) :
    unmarshal α hl d (marshal α hl q) = some q := by
  cases q with
  | inspect h what =>
    cases what <;> simp [unmarshal,marshal,fillFocus,Layout.back]
  | _ => simp only [unmarshal,marshal,fillPatch,fillFocus,Layout.back,recover_patch,Option.map]

def envSize (n l : ℕ) := n+1+n + packetBits l

def envelopeCode (n : ℕ) (α : Alphabet l) : Layout (Boundary n × Packet l) (envSize n l) :=
  (boundaryCode n).pair (packetLayout α)

end
end Om
