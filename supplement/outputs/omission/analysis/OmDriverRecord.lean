import OmDriverCount

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section
variable (K : SourceRun l) {X Y : Type} {d b : ℕ}

def observations (l : ℕ) (e : Responses l) (t : Trail (Small l)) (i : ScaleIndex l) :=
  after (decodeBlock (2^(16*l)) (block l) (guess l) (e t) i) (report (ordering l))

theorem driver_permit (p : Patch l) :
    Evaluated K (permit (guess l) (K.table p.h.val p.c.val) p.U p.v) (!(K.issue (.denied p))) := by
  rw [permit,forEvery]
  apply Evaluated.map
  apply Evaluated.send (K := K) (.denied p) (matrixRank (width (wires l)) (space l))
    (room_mask (enough K.hl)) _ (.mask p) (fun _ => rfl)
  intro A
  rw [same_mask]
  exact Evaluated.map K (Evaluated.emit (K := K) _) Bool.not

def weighs (p : Patch l) (x : ScalePoint p.U) :=
  after (permit (guess l) (K.table p.h.val p.c.val) p.U x.1) fun ok =>
    ok && decide (x.2.val < (2^(16*l))^(Fintype.card (Blk p.U) - WeightedPredictor.dist p.v x.1))

theorem driver_weight (p : Patch l) (k : Degree l)
    (f : Aff k.val (space l)) (y : Bits k.val) :
    Evaluated K (quantify fun x => after (weighs K p x) fun ok =>
      ok && decide (f.apply (label (space l) x) = y)) (K.issue (.weight p k f y)) := by
  apply Evaluated.send (K := K) (.weight p k f y) (pointCode K.alphabet p)
    (room_point (enough K.hl) p) _ (.point p k f y) (fun _ => rfl)
  intro x
  exact Evaluated.map K (Evaluated.map K (driver_permit K {p with v := x.1}) (fun ok =>
    ok && decide (x.2.val < (2^(16*l))^(Fintype.card (Blk p.U) - WeightedPredictor.dist p.v x.1))))
    (fun ok => ok && decide (f.apply (label (space l) x) = y))

def received (r : Answers l) (p : Patch l) : ℝ :=
  if !(r (.denied p)) then (numerator (space l) (fun k => r (.tests p k)) : ℝ)/2 else 0

theorem driver_score (p : Patch l) :
    Evaluated K (scoreBlock (2^(16*l)) (block l) (guess l) (K.table p.h.val p.c.val) p.U p.v)
      (received (K.issue) p) := by
  rw [scoreBlock,received]
  apply Evaluated.next (K := K) (Evaluated.raise (K := K) (Evaluated.raise (K := K) (Evaluated.raise (K := K) (driver_permit K p))))
  split
  · exact driver_count K (weighs K p) (fun k f y => K.issue (.weight p k f y))
      (.lost p) (.tests p) (.bin p) (.tuple p) (fun _ _ _ => rfl) (fun _ _ => rfl)
      (weight_silence _ _ _ p) (fun _ _ => rfl) (driver_weight K p)
  · exact Evaluated.emit (K := K) 0

theorem driver_sheet (h : Past l) (i : ScaleIndex l) :
    Evaluated K (observations l K.table h.val i) (reported (K.issue) h i) := by
  have scores := Evaluated.rows (K := K) (fun u => Evaluated.rows (K := K) fun y => driver_score K (held h i u y))
  let read := fun P : Finset (Large l × Large l) =>
    readout (j := arity l)
      (((rootList (candidates P (2^(16*l)) (Fintype.card (Large l)/3))).get? i.2.2).getD 0)
  exact Evaluated.map K (Evaluated.map K (Evaluated.map K scores (gatherFrom i)) read) (report (ordering l))

theorem driver_inspect (h : Past l) (r : Purpose l)
    (p : ScaleIndex l → Short (guess l) 4 Bool)
    (hp : ∀ i, Evaluated K (p i) (inspectResult K.φ h i (reported (K.issue) h i) r)) :
    Evaluated K (quantify p) (K.issue (.inspect h r)) := by
  apply Evaluated.send (K := K) (.inspect h r) (bookCode K.alphabet)
    (room_index (enough K.hl)) _ (.sheet h r) (fun _ => rfl)
  intro i
  rw [same_sheet]
  exact hp i

theorem driver_candidate (h : Past l) :
    Evaluated K (candPlan K.φ (observations l K.table) h.val) (K.issue (.inspect h .candidate)) := by
  rw [candPlan]
  apply Evaluated.raise
  apply Evaluated.raise
  apply driver_inspect K
  intro i
  exact Evaluated.map K (driver_sheet K h i) (fun B => decide (∃ u : Board l, K.φ (B.2 u) = true))

end
end Om
