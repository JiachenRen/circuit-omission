import OmGridRun
import OmShortIndex

/- Project a padded collection of witness blocks to a unique answer vector.
   An answer may depend on its description, even when two circuits agree. -/
namespace Om
open SatGrid ListSearch Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {j n r K b : ℕ}

def flags (z : Word j) := univ.filter fun i => z i = true

def actual (B : Fin j → Word n → Prop) : Word j :=
  fun i => decide (∃ x, B i x)

abbrev Slot (j n : ℕ) := Fin j × Option (Fin n)

def flag (L : Slot j n ↪ Fin r) (x : Word r) : Word j :=
  fun i => x (L (i,none))

def cert (L : Slot j n ↪ Fin r) (x : Word r) (i : Fin j) : Word n :=
  fun t => x (L (i,some t))

def Accepts (L : Slot j n ↪ Fin r) (B : Fin j → Word n → Prop) (c : ℕ) (x : Word r) :=
  (flags (flag L x)).card = c ∧ (∀ i ∈ flags (flag L x), B i (cert L x i)) ∧
    ∀ t, t ∉ Set.range L → x t = false

def query (L : Slot j n ↪ Fin r) (B : Fin j → Word n → Prop)
    (c : ℕ) (H : Word j → Bits K) (x : Word r) : Bits K :=
  if Accepts L B c x then H (flag L x) else 0

theorem packing (h : j * (n+1) ≤ r) : Nonempty (Slot j n ↪ Fin r) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa [Slot,Fintype.card_prod] using h

theorem census_unique (L : Slot j n ↪ Fin r) (B : Fin j → Word n → Prop) (x : Word r)
    (h : Accepts L B (flags (actual B)).card x) : flag L x = actual B := by
  have sub : flags (flag L x) ⊆ flags (actual B) := fun i hi =>
    mem_filter.mpr ⟨mem_univ _,decide_eq_true (show ∃ z, B i z from ⟨_,h.2.1 i hi⟩)⟩
  have he := eq_of_subset_of_card_le sub h.1.ge
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [flags] using (show i ∈ flags (flag L x) ↔ i ∈ flags (actual B) by rw [he])

theorem census_exists (L : Slot j n ↪ Fin r) (B : Fin j → Word n → Prop) :
    ∃ x, Accepts L B (flags (actual B)).card x := by
  have ex (i : Fin j) : ∃ z, actual B i = true → B i z := by
    by_cases h : ∃ z, B i z
    · obtain ⟨z,hz⟩ := h; exact ⟨z,fun _ => hz⟩
    · exact ⟨fun _ => false,fun ht => (h (of_decide_eq_true ht)).elim⟩
  choose w hw using ex
  let data (p : Slot j n) : Bool := match p.2 with
    | none => actual B p.1
    | some t => w p.1 t
  let x := fun t => if h : t ∈ Set.range L then data (Classical.choose h) else false
  have he (p) : x (L p) = data p := by
    have h : L p ∈ Set.range L := ⟨p,rfl⟩
    dsimp [x]
    rw [dif_pos h,L.injective (Classical.choose_spec h)]
  have hz : flag L x = actual B := funext (fun i => he (i,none))
  refine ⟨x,?_,?_,fun t ht => dif_neg ht⟩
  · rw [hz]
  · rw [hz]
    intro i hi
    rw [show cert L x i = w i from funext (fun t => he (i,some t))]
    exact hw i (mem_filter.mp hi).2

def Legal (f : Word r → Bits K) (y : Bits K) :=
  (univ.image f).card ≤ 2 → y ∉ univ.image f

theorem census_exclusion (L : Slot j n ↪ Fin r) (B : Fin j → Word n → Prop)
    (H : Word j → Bits K) (y : Bits K)
    (h : Legal (query L B (flags (actual B)).card H) y) : H (actual B) ≠ y := by
  let f := query L B (flags (actual B)).card H
  have sub : univ.image f ⊆ {0,H (actual B)} := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    dsimp [f,query]
    split
    · rename_i hx; rw [census_unique L B x hx]; simp
    · simp
  have cap : (univ.image f).card ≤ 2 := (card_le_card sub).trans
    ((card_insert_le _ _).trans (by simp))
  obtain ⟨x,hx⟩ := census_exists L B
  intro eq
  exact h cap (mem_image.mpr ⟨x,mem_univ _,by
    rw [query,if_pos hx,census_unique L B x hx,eq]⟩)

variable {G F : Type} [Field G] [Fintype G] [Field F] [Fintype F] [DecidableEq F]

abbrev Labels (G : Type) (n : ℕ) := Cell G × Option (Fin n)

def batch (ord : Fin j ≃ Labels G n) (W : Finset (Word n)) (i : Fin j) (x : Word n) :=
  x ∈ W ∧ (ord i).1 ∈ graph G x ∧ ∀ t, (ord i).2 = some t → x t = true

def report (ord : Fin j ≃ Labels G n) (z : Word j) : Record (Cell G) n :=
  (univ.filter fun e => z (ord.symm (e,none)) = true, fun e t => z (ord.symm (e,some t)))

theorem batch_exact (ord : Fin j ≃ Labels G n) (W : Finset (Word n)) :
    report ord (actual (batch ord W)) = truth (graph G) W := by
  apply Prod.ext
  · ext e
    simp [report,actual,batch,truth,support,load,card_pos,Finset.Nonempty]
  · funext e i
    apply Bool.eq_iff_iff.mpr
    simp [report,actual,batch,truth,answers,bits]

def hashReport (b : ℕ) (U : Finset F) (A : Mat K b) (z : Word j) : Bits K :=
  A.mulVec (packed b (restrictW (codeword z) U))

def table (s m K b a : ℕ) (ord : Fin j ≃ Labels G n)
    (e : Finset (Word n) → ℕ → Finset F → Mat K b → Bits K)
    (W : Finset (Word n)) (i : Index j m (Fintype.card F / 3 / s) F) :=
  report ord (decode s m K b a (e W) j i)

theorem table_complete (s m K b a : ℕ) (ord : Fin j ≃ Labels G n) (L : Slot j n ↪ Fin r)
    (e : Finset (Word n) → ℕ → Finset F → Mat K b → Bits K)
    (legal : ∀ W c U A, U.card = m →
      Legal (query L (batch ord W) c (hashReport b U A)) (e W c U A))
    (hs : 4096 ≤ s) (hj : j ≤ s) (hq : s^5 ≤ Fintype.card F) (hm : m = 8192*(K+7))
    (hmq : 4*m ≤ Fintype.card F) (hb : Fintype.card F ^ m ≤ 2^b)
    (ha : Fintype.card F ^ m * s ^ m ≤ 2^a) (W : Finset (Word n)) :
    ∃ i, table s m K b a ord e W i = truth (graph G) W := by
  obtain ⟨i,hi⟩ := short_index s m K b a (actual (batch ord W)) (e W)
    (fun U hU A => census_exclusion L _ (hashReport b U A) _ (legal W _ _ _ hU))
    hs hj hq hm hmq hb ha
  exact ⟨i,by rw [table,hi,batch_exact]⟩

end
end Om
