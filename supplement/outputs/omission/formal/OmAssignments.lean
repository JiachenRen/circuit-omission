import OmFinite

/- Total finite searches, including all values for a dependent word
   table. No test for equality of functions is used in the search. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500
variable {X : Type} {Y : X → Type} [DecidableEq X]

def changeAt (f : ∀ i, Y i) (x : X) (v : Y x) (y : X) : Y y :=
  if h : x = y then h ▸ v else f y

def assignments (d : ∀ i, Y i) (vs : ∀ i, List (Y i)) : List X → List (∀ i, Y i)
  | [] => [d]
  | x::xs => (assignments d vs xs).bind fun f => (vs x).map (changeAt f x)

theorem assignment_exists (d : ∀ i, Y i) (vs : ∀ i, List (Y i)) (h : ∀ i v, v ∈ vs i)
    (xs : List X) (w : ∀ i, Y i) : ∃ f ∈ assignments d vs xs, ∀ i ∈ xs, f i = w i := by
  induction xs with
  | nil => exact ⟨d,by simp [assignments],by simp⟩
  | cons x xs ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨changeAt f x (w x),List.mem_bind.mpr ⟨f,hf,List.mem_map.mpr ⟨_,h _ _,rfl⟩⟩,?_⟩
    intro i hi
    by_cases e : x = i
    · subst i; simp [changeAt]
    · exact (dif_neg e).trans (he i ((List.mem_cons.mp hi).resolve_left (Ne.symm e)))

theorem assignment_default (d : ∀ i, Y i) (vs : ∀ i, List (Y i)) (xs : List X)
    (f : ∀ i, Y i) (hf : f ∈ assignments d vs xs) (i : X) (hi : i ∉ xs) : f i = d i := by
  induction xs generalizing f with
  | nil => rw [assignments,List.mem_singleton] at hf; rw [hf]
  | cons x xs ih =>
    obtain ⟨g,hg,h⟩ := List.mem_bind.mp hf
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    rw [List.mem_cons,not_or] at hi
    rw [changeAt,dif_neg (Ne.symm hi.1)]
    exact ih _ hg hi.2

def vectors {Z : Type} (vs : List Z) : (m : ℕ) → List (Fin m → Z)
  | 0 => [Fin.elim0]
  | m+1 => vs.bind fun z => (vectors vs m).map (Fin.cons z)

theorem vectors_all {Z : Type} (vs : List Z) (h : ∀ z, z ∈ vs) {m}
    (w : Fin m → Z) : w ∈ vectors vs m := by
  induction m with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ m ih =>
    refine List.mem_bind.mpr ⟨w 0,h _,List.mem_map.mpr ⟨_,ih (fun i => w i.succ),?_⟩⟩
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i

def allTapes (k : ℕ) : List Tape :=
  assignments (Y := fun _ => Bool) (fun _ => false) (fun _ => [false,true]) (allP k)

abbrev RawTable := ∀ c : Description, Bits (width c.r)

def allTables (k : ℕ) : List RawTable :=
  assignments (Y := fun c : Description => Bits (width c.r)) (fun _ => fun _ => 0)
    (fun _ => vectors [0,1] _) (allD k)

theorem tapes_cover (k : ℕ) (a : Tape) :
    ∃ f ∈ allTapes k, ∀ i : Point, i.1 ≤ k → f i = a i := by
  obtain ⟨f,hf,h⟩ := assignment_exists (Y := fun _ => Bool) (fun _ => false)
    (fun _ => [false,true]) (fun _ v => by cases v <;> simp) (allP k) a
  exact ⟨f,hf,fun i hi => h i ((allP_iff ..).mpr hi)⟩

theorem tapes_blank (k : ℕ) (a : Tape) (h : a ∈ allTapes k)
    (p : Point) (hp : k < p.1) : a p = false := by
  exact assignment_default _ _ (allP k) a h p (mt (allP_iff ..).mp (not_le_of_gt hp))

theorem tables_cover (k : ℕ) (a : RawTable) :
    ∃ f ∈ allTables k, ∀ c, sizeD c ≤ k → f c = a c := by
  have hb (v : ZMod 2) : v ∈ ([0,1] : List (ZMod 2)) := by
    have ht := ZMod.val_lt v
    rcases (show v.val = 0 ∨ v.val = 1 by omega) with h|h
    · simp [show v = 0 from ZMod.val_injective _ h]
    · simp [show v = 1 from ZMod.val_injective _ h]
  obtain ⟨f,hf,h⟩ := assignment_exists (Y := fun c : Description => Bits (width c.r))
    (fun _ => fun _ => 0) (fun _ => vectors _ _) (fun _ => vectors_all _ hb) (allD k) a
  exact ⟨f,hf,fun c hc => h c ((allD_iff ..).mpr hc)⟩

end
end Om
