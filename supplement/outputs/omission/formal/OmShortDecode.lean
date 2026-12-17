import OmShortCount

/- Matrix exclusions use one short universal block. Weight estimation
   consumes three more. The only outer tabulations here are over F. -/
namespace Om
open Finset
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1900000
set_option maxRecDepth 1200
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {K a b j : ℕ} (s m : ℕ)

abbrev Excl (F : Type) (K a : ℕ) := Finset F → Mat K a → Bits K

def permit (b : ℕ) (e : Excl F K a) (U : Finset F) (v : BWord U) : Short b 1 Bool :=
  forEvery fun A : Mat K a => .ret (decide (A.mulVec (packed a v) ≠ e U A))

theorem permit_iff {S : Dispatch b} (h : correctTo S 1) (hm : K*a ≤ b) (e : Excl F K a)
    (U : Finset F) (v : BWord U) : interp S (permit b e U v) = true ↔ v ∈ allowed K a e U := by
  have hc : Fintype.card (Mat K a) ≤ 2^b := by
    rw [card_mat]; exact Nat.pow_le_pow_right (by decide) hm
  rw [permit,forEvery_iff h _ hc]
  simp [interp,allowed]

def scoreBlock (b : ℕ) (e : Excl F K a) (U : Finset F) (v : BWord U) : Short b 4 ℝ :=
  .seq (.up (.up (.up (permit b e U v)))) fun ok =>
    if ok then countBlock (label a) fun x : Pt s m U =>
      after (permit b e U x.1) fun good =>
        good && decide (x.2.val < s^(Fintype.card (Blk U) - WeightedPredictor.dist v x.1))
    else .ret 0

theorem score_eq {S : Dispatch b} (h : correctTo S 4) (hr : roomFor a b)
    (hm : K*a ≤ b) (hw : Fintype.card F ^ m * s ^ m ≤ 2^a)
    (e : Excl F K a) (U : Finset F) (hu : U.card ≤ m) (v : BWord U) :
    interp S (scoreBlock s m b e U v) = wordEst s m K a a e U v := by
  have hp := permit_iff (below (below (below h))) hm e U
  have hx : Fintype.card (Pt s m U) ≤ 2^b := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_coe]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Fintype.card_pos hu)).trans
      (hw.trans (Nat.pow_le_pow_right (by decide) (hr a le_rfl).1))
  rw [scoreBlock,interp,interp,interp,interp,wordEst]
  split
  · rename_i hv
    rw [if_pos ((hp v).mp hv)]
    apply countBlock_eq _ _ h _ _ hx hr
    intro x
    simp [interp_after,hp,weightSet]
  · rename_i hv
    rw [if_neg (mt (hp v).mpr hv),interp]

def pairsBlock (b : ℕ) (e : Excl F K a) (T : Finset F) (vals : F → F) :
    Short b 4 (Finset (F × F)) :=
  after (.tab (fun u => Short.tab fun y =>
    scoreBlock s m b e (insert u T) (blockWord T vals u y))) fun scores =>
    T.image (fun t => (t, vals t)) ∪
      (univ \ T).biUnion fun u =>
        (top (scores u) (fun y => (Fintype.equivFin F y : ℕ)) (s^2)).image fun y => (u,y)

theorem pairs_eq {S : Dispatch b} (h : correctTo S 4) (hr : roomFor a b)
    (hm : K*a ≤ b) (hw : Fintype.card F ^ m * s ^ m ≤ 2^a) (e : Excl F K a)
    (T : Finset F) (ht : T.card < m) (vals : F → F) :
    interp S (pairsBlock s m b e T vals) = pairs s m K a a e T vals := by
  have hall : (fun u y => interp S (scoreBlock s m b e (insert u T) (blockWord T vals u y))) =
      (fun u y => wordEst s m K a a e (insert u T) (blockWord T vals u y)) := by
    funext u y
    exact score_eq _ _ h hr hm hw _ _ ((card_insert_le ..).trans ht) _
  have tab : interp S (.tab (fun u => Short.tab fun y =>
      scoreBlock s m b e (insert u T) (blockWord T vals u y))) =
      (fun u y => wordEst s m K a a e (insert u T) (blockWord T vals u y)) := by
    rw [interp]
    funext u
    rw [interp]
    exact congrFun hall u
  rw [pairsBlock,interp_after,tab]
  rfl

def decodeBlock (b : ℕ) (e : ℕ → Excl F K a) (ι : Codes j m s F) : Short b 4 (Fin j → Bool) :=
  after (pairsBlock s m b (e ι.1) (ptsSet ι.2.1) (ptsVal ι.2.1)) fun P =>
    readout (((rootList (candidates P s (Fintype.card F / 3))).get? ι.2.2).getD 0)

theorem decode_eq {S : Dispatch b} (h : correctTo S 4) (hr : roomFor a b)
    (hm : K*a ≤ b) (hw : Fintype.card F ^ m * s ^ m ≤ 2^a) (mp : 0 < m)
    (e : ℕ → Excl F K a) (ι : Codes j m s F) :
    interp S (decodeBlock s m b e ι) = decode s m K a a e j ι := by
  have ht : (ptsSet ι.2.1).card < m := by
    apply card_image_le.trans_lt
    rw [card_univ,Fintype.card_fin]
    omega
  rw [decodeBlock,interp_after,pairs_eq _ _ h hr hm hw _ _ ht,decode]

end
end Om
