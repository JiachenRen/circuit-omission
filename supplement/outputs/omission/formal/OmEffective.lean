import OmFind

/- Each bit is returned by iterating a natural-number recursion on its
   address size. The only external inputs to the executable functions are
   the clock data and integer acceptance estimators. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 1800

structure JobQ where
  exp : ℕ
  start : ℕ
  meter : Meter

def representsQ (M : ClockQ) (j : JobQ) :=
  j.exp = M.exp ∧ j.start = M.start ∧ accurate M j.meter

abbrev StateQ := ℕ × Page

def jump (j : JobQ) (q : StateQ) : StateQ :=
  let n := nextSize j.exp (max q.1 j.start)
  let k := n^j.exp
  (k,findPage q.1 k n j.meter q.2)

def stages (J : ℕ → JobQ) : ℕ → StateQ
  | 0 => (0,startPage)
  | i+1 => jump (J i) (stages J i)

def diagonalTape (J : ℕ → JobQ) : Tape := fun p => (stages J p.1).2.1 p
def diagonalMenu (J : ℕ → JobQ) : Table := fun c => (stages J (cost c.net)).2.2 c

def stateOf (R : RecordQ) : StateQ := (R.cut,pageAt R)

theorem jump_ok (M : ClockQ) (j : JobQ) (hj : representsQ M j) (R : RecordQ) :
    ∃ S, stateOf S = jump j (stateOf R) ∧ followsQ M R S := by
  let n := nextSize M.exp (max R.cut M.start)
  have hh : ∃ m, max R.cut M.start < n ∧ SmallStage n M.exp m :=
    explicit_size M.exp (max R.cut M.start)
  obtain ⟨m,hn,scale⟩ := hh
  obtain ⟨thin,blank,ok,agr,loss⟩ := find_spec M j.meter hj.2.2 R n m hn scale
  let z := findPage R.cut (n^M.exp) n j.meter (pageAt R)
  let S : RecordQ := ⟨n^M.exp,z.1,z.2,thin,blank,ok⟩
  have bound : n ≤ n^M.exp := Nat.le_self_pow (by have := M.pos; omega : M.exp ≠ 0) _
  obtain ⟨hd,hs⟩ := max_lt_iff.mp hn
  refine ⟨S,?_,hd.trans_le bound,agr,n,hs,bound,M.bound n hs,loss⟩
  simp only [jump,hj.1,hj.2.1]
  rfl

theorem stages_ok (M : ℕ → ClockQ) (J : ℕ → JobQ) (h : ∀ i, representsQ (M i) (J i)) :
    ∃ R : ℕ → RecordQ, (∀ i, stateOf (R i) = stages J i) ∧
      ∀ i, followsQ (M i) (R i) (R (i+1)) := by
  let R : ℕ → RecordQ := Nat.rec initial fun i r => Classical.choose (jump_ok (M i) (J i) (h i) r)
  have next (i : ℕ) : stateOf (R (i+1)) = jump (J i) (stateOf (R i)) ∧
      followsQ (M i) (R i) (R (i+1)) := Classical.choose_spec (jump_ok _ _ (h i) (R i))
  refine ⟨R,?_,fun i => (next i).2⟩
  intro i
  induction i with
  | zero => rfl
  | succ i ih => rw [(next i).1,ih,stages]

theorem effective_diagonal (M : ℕ → ClockQ) (J : ℕ → JobQ)
    (h : ∀ i, representsQ (M i) (J i)) :
    sparse (diagonalTape J) ∧ (∀ c, Legal (valueD (diagonalTape J) c) (diagonalMenu J c)) ∧
    ∀ i, ∃ n, (M i).start < n ∧ lose ((M i).tests n) n (diagonalTape J) (diagonalMenu J) := by
  obtain ⟨R,he,hf⟩ := stages_ok M J h
  obtain ⟨a,y,ha⟩ := chain_limit M R hf
  have lo (i : ℕ) : i ≤ (R i).cut := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hf i).1)
  have ea : diagonalTape J = a := by
    funext p
    rw [diagonalTape,← he]
    exact ((ha p.1).1 p (lo _)).symm
  have ey : diagonalMenu J = y := by
    funext c
    rw [diagonalMenu,← he]
    exact ((ha (sizeD c)).2 c (lo _)).symm
  rw [ea,ey]
  refine ⟨?_,?_,?_⟩
  · intro n u v hu hv
    exact (R n).thin n u v (((ha n).1 _ (lo n)).symm.trans hu) (((ha n).1 _ (lo n)).symm.trans hv)
  · intro c
    let k := sizeD c
    have hv := stable_value (R k).a a c (fun p hp => (ha k).1 p (hp.trans (lo k)))
    rw [hv,(ha k).2 c (lo k)]
    exact (R k).ok c (lo k)
  · intro i
    obtain ⟨n,hs,hn,hb,hl⟩ := (hf i).2.2
    exact ⟨n,hs,transfer_loss _ _ _ (ha (i+1)) _ hb n hn hl⟩

end
end Om
