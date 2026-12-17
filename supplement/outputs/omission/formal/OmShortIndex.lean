import Mathlib.Data.Nat.Log
import OmExclusion
import OmCount
import OmPredictor
import OmHeldOut
import OmRootOrder
import SatGrid

/- R39 assembled: legal exclusions at the true census give a short index decoding to the
   whole answer vector. -/
namespace Om
open Finset Polynomial
open scoped Classical

set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Use additive coordinates whenever available. The counting argument
    needs only injectivity and therefore still applies to other fields. -/
noncomputable def blockBits {T : Type} [Fintype T] [AddCommGroup T] (b : ℕ) (x : T) : Bits b :=
  if h : ∃ f : T →+ Bits b, Function.Injective f then h.choose x else toBits b x

theorem blockBits_injective {T : Type} [Fintype T] [AddCommGroup T] {b : ℕ}
    (h : Fintype.card T ≤ 2^b) : Function.Injective (blockBits (T := T) b) := by
  unfold blockBits
  by_cases hx : ∃ f : T →+ Bits b, Function.Injective f
  · simpa only [dif_pos hx] using hx.choose_spec
  · simpa only [dif_neg hx] using toBits_injective h

abbrev Blk (U : Finset F) := {u : F // u ∈ U}
abbrev BWord (U : Finset F) := Blk U → F

/-- The Reed–Solomon codeword of an answer vector. -/
noncomputable def codeword {j : ℕ} (z : Fin j → Bool) (u : F) : F := (SatGrid.encode F z).eval u

/- Compute a whole block by concatenating the coordinates of individual
   symbols in increasing site order. The fallback is for the abstract
   result on arbitrary fields. The binary instances never need it. -/
def symbolWidth (F : Type) [Fintype F] := Nat.log 2 (Fintype.card F)

def tile {w d : ℕ} {U : Finset F} (u : F ≃ Fin (Fintype.card F))
    (enc : F → Bits w) (v : BWord U) : Bits d := fun i =>
  if hi : i.val < U.card*w then
    let t := finProdFinEquiv.symm (⟨i.val,hi⟩ : Fin (U.card*w))
    enc (v ((orderedSites u U).symm t.1)) t.2
  else 0

omit [Field F] in
theorem tile_digit {w d : ℕ} {U : Finset F} (u : F ≃ Fin (Fintype.card F))
    (enc : F → Bits w) (v : BWord U) (h : U.card*w ≤ d) (x : Blk U) (i : Fin w) :
    tile (d := d) u enc v (Fin.castLE h (finProdFinEquiv (orderedSites u U x,i))) =
      enc (v x) i := by
  let j := finProdFinEquiv (orderedSites u U x,i)
  have hi : (Fin.castLE h j).val < U.card*w := j.isLt
  rw [tile,dif_pos hi]
  change enc (v ((orderedSites u U).symm (finProdFinEquiv.symm j).1)) (finProdFinEquiv.symm j).2 = _
  simp only [j,Equiv.symm_apply_apply]

def coordinatesFit (F : Type) [Fintype F] (n d : ℕ) :=
  Fintype.card F ≤ 2^symbolWidth F ∧ n*symbolWidth F ≤ d

noncomputable def packed (b : ℕ) {U : Finset F} (v : BWord U) : Bits b :=
  if coordinatesFit F U.card b then
    tile (Fintype.equivFin F) (blockBits (symbolWidth F)) v
  else blockBits b v

theorem packed_injective {b : ℕ} {U : Finset F} (h : Fintype.card (BWord U) ≤ 2^b) :
    Function.Injective (packed (F := F) (U := U) b) := by
  by_cases hc : coordinatesFit F U.card b
  · intro x y e
    simp only [packed,if_pos hc] at e
    funext j
    apply blockBits_injective hc.1
    funext i
    rw [← tile_digit (Fintype.equivFin F) (blockBits (symbolWidth F)) x hc.2 j i,← tile_digit (Fintype.equivFin F) (blockBits (symbolWidth F)) y hc.2 j i,e]
  · intro x y e
    apply blockBits_injective h
    simpa only [packed,if_neg hc] using e

omit [Field F] in
theorem binary_fit {d w : ℕ} {U : Finset F} (hq : Fintype.card F = 2^w)
    (h : Fintype.card F ^ U.card ≤ 2^d) : coordinatesFit F U.card d := by
  rw [hq,← pow_mul,mul_comm w] at h
  have e : symbolWidth F = w := by rw [symbolWidth,hq,Nat.log_pow (by decide : 1 < 2)]
  rw [coordinatesFit,e,hq]
  exact ⟨le_rfl,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h⟩


def restrictW (c : F → F) (U : Finset F) : BWord U := fun u => c u.1

variable (s m K b a : ℕ)

/-- Words on a block avoiding every listed hash exclusion, (5). -/
noncomputable def allowed (e : Finset F → Mat K b → Bits K) (U : Finset F) : Finset (BWord U) :=
  univ.filter fun v => ∀ A : Mat K b, A.mulVec (packed b v) ≠ e U A

abbrev Pt (U : Finset F) := BWord U × Fin (s ^ m)

-- The only symbol table has |F| entries. Sort the particular block
-- once and read its digits in that order, including for a short block.
noncomputable instance weightedRank (U : Finset F) (N : ℕ) :
    CountCode (BWord U × Fin N) where
  bound := Fintype.card F ^ U.card * N
  rank := wordPosition (orderedSites (Fintype.equivFin F) U) (Fintype.equivFin F) N

/-- A set whose size is the weight (6) of `v` with respect to `S`. -/
noncomputable def weightSet {U : Finset F} (S : Finset (BWord U)) (v : BWord U) : Finset (Pt s m U) :=
  univ.filter fun p => p.1 ∈ S ∧ (p.2 : ℕ) < s ^ (Fintype.card (Blk U) - WeightedPredictor.dist v p.1)

/-- Estimated weight, zero outside the allowed set. -/
noncomputable def wordEst (e : Finset F → Mat K b → Bits K) (U : Finset F) (v : BWord U) : ℝ :=
  if v ∈ allowed K b e U then estimate (label a) (weightSet s m (allowed K b e U) v) else 0

/-- The word on `insert u T` equal to `vals` on `T` and to `y` at `u`. -/
noncomputable def blockWord (T : Finset F) (vals : F → F) (u y : F) : BWord (insert u T) :=
  fun t => if t.1 = u then y else vals t.1

/-- Predicted list of `s^2` symbols at a held-out point. -/
noncomputable def predList (e : Finset F → Mat K b → Bits K) (T : Finset F) (vals : F → F) (u : F) :
    Finset F :=
  top (fun y => wordEst s m K b a e (insert u T) (blockWord T vals u y))
    (fun y => (Fintype.equivFin F y : ℕ)) (s ^ 2)

/-- Known pairs on `T` and predicted pairs elsewhere. -/
noncomputable def pairs (e : Finset F → Mat K b → Bits K) (T : Finset F) (vals : F → F) :
    Finset (F × F) :=
  T.image (fun t => (t, vals t)) ∪
    (univ \ T).biUnion fun u => (predList s m K b a e T vals u).image fun y => (u, y)

/-- Census value, `m - 1` points with values, and a position in the candidate list. -/
abbrev Index (j m D : ℕ) (F : Type) := Fin (j + 1) × (Fin (m - 1) → F × F) × Fin (D + 1)

def indexRank {X : Type} {n : ℕ} (j m D : ℕ) (field : X ≃ Fin n) :
    Index j m D X ≃ Fin ((j+1)*((n*n)^(m-1)*(D+1))) :=
  radixPair (Equiv.refl _) (radixPair (radixArray _ (radixPair field field)) (Equiv.refl _))

noncomputable instance recordRank (j m D : ℕ) :
    CountCode (Index j m D F) where
  bound := (j+1)*((Fintype.card F * Fintype.card F)^(m-1)*(D+1))
  rank := indexRank j m D (Fintype.equivFin F)

noncomputable def ptsSet {l : ℕ} (pts : Fin l → F × F) : Finset F := univ.image fun i => (pts i).1

noncomputable def ptsVal {l : ℕ} (pts : Fin l → F × F) (t : F) : F :=
  let hits := univ.filter fun i => (pts i).1 = t
  if h : hits.Nonempty then (pts (hits.min' h)).2 else 0

theorem first_value {l : ℕ} (pts : Fin l → F × F) (t : F)
    (h : ∃ i, (pts i).1 = t) :
    ∃ i, (pts i).1 = t ∧ ptsVal pts t = (pts i).2 ∧ ∀ j, (pts j).1 = t → i ≤ j := by
  let hits := univ.filter fun i => (pts i).1 = t
  have hn : hits.Nonempty := by simpa [hits,Finset.Nonempty] using h
  refine ⟨hits.min' hn,(mem_filter.mp (hits.min'_mem hn)).2,?_,?_⟩
  · exact dif_pos hn
  · exact fun j hj => min'_le _ _ (mem_filter.mpr ⟨mem_univ j,hj⟩)

noncomputable def readout {j : ℕ} (p : F[X]) : Fin j → Bool := fun i => decide (p.coeff i = 1)

/-- The short-index decoder (3). -/
noncomputable def decode (e : ℕ → Finset F → Mat K b → Bits K) (j : ℕ)
    (ι : Index j m (Fintype.card F / 3 / s) F) : Fin j → Bool :=
  readout (((rootList (candidates (pairs s m K b a (e ι.1) (ptsSet ι.2.1) (ptsVal ι.2.1)) s
    (Fintype.card F / 3))).get? ι.2.2).getD 0)

lemma weight_card {U : Finset F} (hU : U.card = m) (hs : 1 ≤ s)
    (S : Finset (BWord U)) (v : BWord U) :
    ((weightSet s m S v).card : ℝ) = WeightedPredictor.wt s S v := by
  have he : (weightSet s m S v).card =
      ∑ z ∈ S, s ^ (Fintype.card (Blk U) - WeightedPredictor.dist v z) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
      (fun _ hx => (mem_filter.mp hx).2.1)]
    apply sum_congr rfl
    intro z hz
    let n := s ^ (Fintype.card (Blk U) - WeightedPredictor.dist v z)
    have hn : n ≤ s^m := Nat.pow_le_pow_right hs ((Nat.sub_le _ _).trans
      (by rw [Fintype.card_coe,hU]))
    change _ = n
    rw [← card_range n]
    apply card_bij (fun x _ => x.2.val)
    · intro x hx
      obtain ⟨h,hx'⟩ := mem_filter.mp hx
      apply mem_range.mpr
      dsimp [n]
      rw [← hx']
      exact (mem_filter.mp h).2.2
    · intro x hx y hy eq
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (Fin.ext eq)
    · intro k hk
      have ht := mem_range.mp hk
      exact ⟨(z,⟨k,ht.trans_le hn⟩),mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hz,ht⟩,rfl⟩,rfl⟩
  rw [he,WeightedPredictor.wt]
  push_cast
  rfl

lemma mass_bound (hs : 4096 ≤ s) (hm : m = 8192*(K+7)) (w : ℕ) (hw : w ≤ (2^K-1)^2) :
    (w:ℝ) * (s:ℝ)^(m-(m/8192+1))*8192 ≤ (s:ℝ)^m := by
  have small : w * 8192 ≤ s^(m/8192+1) := by
    have hw' : w ≤ 2^(2*K) := by
      rw [mul_comm, pow_mul]
      exact hw.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    calc w * 8192
      _ ≤ 2^(2*K) * 2^13 := Nat.mul_le_mul_right _ hw'
      _ = 2^(2*K+13) := (pow_add ..).symm
      _ ≤ 2^(12*(m/8192+1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      _ = (2^12)^(m/8192+1) := pow_mul ..
      _ ≤ _ := Nat.pow_le_pow_left hs _
  have hr : (w:ℝ) * 8192 ≤ (s:ℝ)^(m/8192+1) := by exact_mod_cast small
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ (s:ℝ)^(m-(m/8192+1)))).trans
  rw [← pow_add, Nat.add_sub_of_le (by omega : m/8192+1 ≤ m)]

lemma chosen_order : Function.Injective (fun y : F => (Fintype.equivFin F y : ℕ)) :=
  fun _ _ h => (Fintype.equivFin F).injective (Fin.ext h)

lemma pred_update (e : Finset F → Mat K b → Bits K) (c : F → F)
    (U : Finset F) (u : Blk U) :
    predList s m K b a e (U.erase u.val) c u.val =
      top (fun y => wordEst s m K b a e U (Function.update (restrictW c U) u y))
        (fun y => (Fintype.equivFin F y : ℕ)) (s^2) := by
  unfold predList
  congr 1
  funext y
  generalize hT : U.erase u.val = T
  have he : insert u.val T = U := by rw [← hT,insert_erase u.property]
  have aux (V : Finset F) (hv : u.val ∈ V) :
      wordEst s m K b a e V (fun t => if t.val = u.val then y else c t.val) =
      wordEst s m K b a e V (Function.update (restrictW c V) ⟨u.val,hv⟩ y) := by
    congr 1
    funext t
    simp only [Function.update_apply,restrictW,Subtype.ext_iff]
  change wordEst s m K b a e (insert u.val T)
    (fun t => if t.val = u.val then y else c t.val) = _
  rw [he]
  exact aux U u.property

lemma block_success (e : Finset F → Mat K b → Bits K) (c : F → F)
    (U : Finset F) (hU : U.card = m) (hv : restrictW c U ∈ allowed K b e U)
    (hs : 4096 ≤ s) (hq : s^2 ≤ Fintype.card F) (hm : m = 8192*(K+7))
    (hb : Fintype.card F ^ m ≤ 2 ^ b)
    (ha : Fintype.card F ^ m * s ^ m ≤ 2 ^ a) :
    4*(U.filter fun u => c u ∉ predList s m K b a e (U.erase u) c u).card < m := by
  let S := allowed K b e U
  let v := restrictW c U
  have cu : Fintype.card (Blk U) = m := (Fintype.card_coe _).trans hU
  have cw : Fintype.card (BWord U) = Fintype.card F ^ m := by
    rw [Fintype.card_fun,cu]
  have ci : Fintype.card (Pt s m U) ≤ 2^a := by
    rw [Fintype.card_prod,cw,Fintype.card_fin]; exact ha
  have small : S.card ≤ (2^K-1)^2 := excluded_card (packed b (U := U))
    (packed_injective (cw.le.trans hb)) (e U)
  have lo : WeightedPredictor.wt s S v / 256 ≤ wordEst s m K b a e U v := by
    rw [wordEst, if_pos hv, ← weight_card s m hU (by omega)]
    have ht := estimate_ge (label a) (label_injective ci) (weightSet s m S v)
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<256),mul_comm]
    exact ht
  have hi (x : BWord U) : wordEst s m K b a e U x ≤ WeightedPredictor.wt s S x := by
    rw [wordEst,← weight_card s m hU (by omega)]
    split
    · exact estimate_le _ _
    · positivity
  have hp := predictor s hs S v hv (wordEst s m K b a e U) _ chosen_order hq
    (by rw [cu]; omega) (by rw [cu]; exact mass_bound s m K hs hm S.card small) hi lo
  rw [cu] at hp
  apply lt_of_le_of_lt _ hp
  apply Nat.mul_le_mul_left
  apply le_trans _ (card_image_le (f := fun i : Blk U => i.1))
  apply card_le_card
  intro u hu
  obtain ⟨hin,hmiss⟩ := mem_filter.mp hu
  let i : Blk U := ⟨u,hin⟩
  rw [pred_update s m K b a e c U i] at hmiss
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hmiss⟩,rfl⟩

lemma make_pts (T : Finset F) (c : F → F) (ht : T.card = m-1) :
    ∃ pts : Fin (m-1) → F × F, ptsSet pts = T ∧ ∀ t ∈ T, ptsVal pts t = c t := by
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  let pts := fun i => ((f i).val,c (f i).val)
  have hit (t : F) (ht' : t ∈ T) : ∃ i, (pts i).1 = t := by
    obtain ⟨i,hi⟩ := f.surjective ⟨t,ht'⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨pts,?_,?_⟩
  · ext t
    simp only [ptsSet,mem_image,mem_univ,true_and]
    refine ⟨?_,hit t⟩
    rintro ⟨i,rfl⟩
    exact (f i).property
  · intro t ht'
    obtain ⟨i,hi,he,_⟩ := first_value pts t (hit t ht')
    exact he.trans (congrArg c hi)

lemma pred_agree (e : Finset F → Mat K b → Bits K) (T : Finset F) (v c : F → F)
    (hv : ∀ t ∈ T, v t = c t) (u : F) :
    predList s m K b a e T v u = predList s m K b a e T c u := by
  have he (y : F) : blockWord T v u y = blockWord T c u y := by
    funext x
    simp only [blockWord]
    split
    · rfl
    · rename_i h
      exact hv _ ((mem_insert.mp x.property).resolve_left h)
  simp only [predList,he]

lemma pair_bound (e : Finset F → Mat K b → Bits K) (T : Finset F) (v : F → F)
    (hs : 4096 ≤ s) (hq : s^5 ≤ Fintype.card F) :
    (pairs s m K b a e T v).card < (monos s (Fintype.card F / 3)).card := by
  let q := Fintype.card F
  have hl : s^2 ≤ q := (Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 5)).trans hq
  have small : (pairs s m K b a e T v).card ≤ q*s^2 := by
    apply (card_union_le _ _).trans
    have hsub := card_le_univ T
    calc
      _ ≤ T.card + ∑ _u ∈ univ \ T, s^2 := by
        apply Nat.add_le_add card_image_le
        apply card_biUnion_le.trans
        apply sum_le_sum
        intro u _
        exact card_image_le.trans (top_card _ _ chosen_order _ hl).le
      _ ≤ T.card * s^2 + (q-T.card)*s^2 := by
        rw [sum_const,smul_eq_mul,card_sdiff (subset_univ _),card_univ]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by positivity)) _
      _ = _ := by rw [← add_mul,Nat.add_sub_of_le hsub]
  have big : 18*s^3 < q := by
    apply lt_of_lt_of_le _ hq
    rw [show s^5 = s^2*s^3 by ring]
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have h1 := monos_card s (q/3) (by omega)
  have h2 : q < 3*(q/3+1) := by omega
  have h3 : q < 3*s*(q/3/s+1) := by
    have hh := Nat.mod_lt (q/3) (show 0 < s by omega)
    have := Nat.div_add_mod (q/3) s
    nlinarith
  have h4 := Nat.mul_lt_mul_of_lt_of_lt h2 h3
  apply small.trans_lt
  apply Nat.lt_of_mul_lt_mul_left (a := 18*s)
  nlinarith only [Nat.mul_le_mul_left (9*s) h1,h4,Nat.mul_lt_mul_of_pos_left big (by
    change 0 < q; omega : 0 < q)]

/-- **R39.** If every hash exclusion at the true census count is legal, some short index
    decodes to the answer vector. -/
theorem short_index {j : ℕ} (z : Fin j → Bool) (e : ℕ → Finset F → Mat K b → Bits K)
    (hlegal : ∀ U : Finset F, U.card = m → ∀ A : Mat K b,
      A.mulVec (packed b (restrictW (codeword z) U)) ≠
        e (univ.filter fun i => z i = true).card U A)
    (hs : 4096 ≤ s) (hj : j ≤ s) (hq : s ^ 5 ≤ Fintype.card F) (hm : m = 8192 * (K + 7))
    (hmq : 4 * m ≤ Fintype.card F) (hb : Fintype.card F ^ m ≤ 2 ^ b)
    (ha : Fintype.card F ^ m * s ^ m ≤ 2 ^ a) :
    ∃ ι : Index j m (Fintype.card F / 3 / s) F, decode s m K b a e j ι = z := by
  let p := SatGrid.encode F z
  let c := codeword (F := F) z
  let w := (univ.filter fun i => z i = true).card
  let E := e w
  have hl : s^2 ≤ Fintype.card F :=
    (Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 2 ≤ 5)).trans hq
  let bad := fun (U : Finset F) u => c u ∉ predList s m K b a E (U.erase u) c u
  have cert (U : Finset F) (hU : U.card = m) : 4*(U.filter (bad U)).card < m :=
    block_success s m K b a E c U hU (mem_filter.mpr ⟨mem_univ _,hlegal U hU⟩)
      hs hl hm hb ha
  obtain ⟨T,ht,hgood⟩ := held_out m (by omega) (by omega : m ≤ Fintype.card F) bad
    (by intro U hU; convert cert U hU using 4)
  obtain ⟨pts,he,hv⟩ := make_pts m T c ht
  let v := ptsVal pts
  let P := pairs s m K b a E T v
  let G := (univ \ T).filter fun u => ¬ bad (insert u T) u
  have hg : Fintype.card F / 3 < G.card := by
    have hu := filter_card_add_filter_neg_card_eq_card (s := univ \ T) (fun u => bad (insert u T) u)
    rw [card_sdiff (subset_univ _),card_univ] at hu
    have hu' : ((univ \ T).filter fun u => bad (insert u T) u).card + G.card = Fintype.card F - T.card := hu
    rw [ht] at hu'
    have hgood' : 4*((univ \ T).filter fun u => bad (insert u T) u).card < Fintype.card F - (m-1) := by
      convert hgood using 4
    omega
  have hmatch : Fintype.card F / 3 < agree P p := by
    apply hg.trans_le
    apply card_le_card_of_injOn (fun u => (u,c u))
    · intro u hu
      obtain ⟨hu',h⟩ := mem_filter.mp hu
      have hout := (mem_sdiff.mp hu').2
      dsimp [bad] at h
      rw [erase_insert hout,not_not] at h
      apply mem_filter.mpr
      refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨u,hu',mem_image.mpr ⟨c u,?_,rfl⟩⟩),rfl⟩
      rw [pred_agree s m K b a E T v c hv]
      exact h
    · exact fun _ _ _ _ h => congrArg Prod.fst h
  have hp : p ∈ candidates P s (Fintype.card F / 3) :=
    mem_candidates _ _ _ (by omega) (pair_bound s m K b a E T v hs hq)
      p (SatGrid.degree_bound F z hj) hmatch
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (rootList_mem.mpr hp)
  have hi' := i.isLt.trans_eq (rootList_length _)
  have hi'' := hi'.trans_le (candidates_card ..)
  have hw : w < j+1 := Nat.lt_succ_of_le (by simpa using
    (card_le_univ (univ.filter fun i => z i = true)))
  refine ⟨(⟨w,hw⟩,pts,⟨i.val,by omega⟩),?_⟩
  simp only [decode,he]
  change readout (((rootList (candidates P s _)).get? i.val).getD 0) = z
  rw [List.get?_eq_get i.isLt,hi]
  funext t
  cases ht' : z t <;> simp [readout,p,SatGrid.symbol,ht']

end Om
