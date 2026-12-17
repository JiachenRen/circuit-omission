import OmFreeze

/- Diagonalize against any prescribed countable sequence of eventually
   clocked families, with no computability hypothesis on the enumeration.
   The conclusion at this generality is set-theoretic. -/
namespace Om
open ListSearch
noncomputable section
set_option maxHeartbeats 1300000

structure ClockQ where
  tests : ℕ → TestQ
  exp : ℕ
  pos : 1 ≤ exp
  start : ℕ
  bound : ∀ n, start < n → boundedQ (tests n) (n^exp)

def agreesQ (R : RecordQ) (a : Tape) (y : Table) := agreeTo R.cut R.a a R.y y

theorem transfer_loss (R : RecordQ) (a : Tape) (y : Table) (ha : agreesQ R a y)
    (M : TestQ) (hb : boundedQ M R.cut) (n : ℕ) (hn : n ≤ R.cut)
    (h : lose M n R.a R.y) : lose M n a y := by
  have eq (x : Word n) : a ⟨n,x⟩ = R.a ⟨n,x⟩ := ha.1 _ hn
  simpa only [lose,eq,stable_chance hb ha] using (show lose M n R.a R.y from h)

def followsQ (M : ClockQ) (R S : RecordQ) :=
  R.cut < S.cut ∧ agreesQ R S.a S.y ∧
  ∃ n, M.start < n ∧ n ≤ S.cut ∧ boundedQ (M.tests n) S.cut ∧ lose (M.tests n) n S.a S.y

theorem advance (M : ClockQ) (R : RecordQ) : ∃ S, followsQ M R S := by
  obtain ⟨n,m,h,scale⟩ := cofinal_stage M.exp (max R.cut M.start)
  obtain ⟨hf,hs⟩ := max_lt_iff.mp h
  obtain ⟨S,he,ha,hl⟩ := extend_stage R _ _ m hf scale M.pos (M.tests n) (M.bound n hs)
  have hn : n ≤ S.cut := he.symm ▸ Nat.le_self_pow (by have := M.pos; omega : M.exp ≠ 0) n
  exact ⟨S,hf.trans_le hn,ha,n,hs,hn,by rw [he]; exact M.bound n hs,loss_of_strong hl⟩

def blankQ : RecordQ :=
  ⟨0,fun _ => false,fun c => Classical.choose (legal_word (le_max_left 2 _)
    (valueD (fun _ => false) c)),by simp [sparse],fun _ _ => rfl,
    fun c _ => Classical.choose_spec (legal_word (le_max_left 2 _) (valueD (fun _ => false) c))⟩

theorem chain_exists (M : ℕ → ClockQ) :
    ∃ R : ℕ → RecordQ, ∀ i, followsQ (M i) (R i) (R (i+1)) := by
  let R : ℕ → RecordQ := Nat.rec blankQ fun i s => Classical.choose (advance (M i) s)
  exact ⟨R,fun i => Classical.choose_spec (advance (M i) (R i))⟩

theorem chain_limit (M : ℕ → ClockQ) (R : ℕ → RecordQ)
    (h : ∀ i, followsQ (M i) (R i) (R (i+1))) :
    ∃ a y, ∀ i, agreesQ (R i) a y := by
  have lower (i : ℕ) : i ≤ (R i).cut := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h i).1)
  have stable (i j : ℕ) (hij : i ≤ j) :
      (R i).cut ≤ (R j).cut ∧ agreesQ (R i) (R j).a (R j).y := by
    induction j,hij using Nat.le_induction with
    | base => exact ⟨le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    | succ j _ ih =>
      have hh := (h j).2.1
      exact ⟨ih.1.trans (h j).1.le,
        fun p hp => (hh.1 p (hp.trans ih.1)).trans (ih.2.1 p hp),
        fun c hc => (hh.2 c (hc.trans ih.1)).trans (ih.2.2 c hc)⟩
  refine ⟨fun p => (R p.1).a p,fun c => (R (sizeD c)).y c,fun i => ⟨?_,?_⟩⟩
  · intro p hp
    rcases le_total i p.1 with hh|hh
    · exact (stable _ _ hh).2.1 p hp
    · exact ((stable _ _ hh).2.1 p (lower _)).symm
  · intro c hc
    rcases le_total i (sizeD c) with hh|hh
    · exact (stable _ _ hh).2.2 c hc
    · exact ((stable _ _ hh).2.2 c (lower _)).symm

theorem diagonal (M : ℕ → ClockQ) :
    ∃ a : Tape, ∃ y : Table, sparse a ∧ (∀ c, Legal (valueD a c) (y c)) ∧
      ∀ i, ∃ n, (M i).start < n ∧ lose ((M i).tests n) n a y := by
  obtain ⟨R,h⟩ := chain_exists M
  obtain ⟨a,y,ha⟩ := chain_limit M R h
  have lo (i : ℕ) : i ≤ (R i).cut := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h i).1)
  refine ⟨a,y,?_,?_,?_⟩
  · intro n u v hu hv
    exact (R n).thin n u v (((ha n).1 _ (lo n)).symm.trans hu) (((ha n).1 _ (lo n)).symm.trans hv)
  · intro c
    let k := sizeD c
    have hv := stable_value (R k).a a c (fun p hp => (ha k).1 p (hp.trans (lo k)))
    rw [hv,(ha k).2 c (lo k)]
    exact (R k).ok c (lo k)
  · intro i
    obtain ⟨n,hs,hn,hb,hl⟩ := (h i).2.2
    exact ⟨n,hs,transfer_loss _ _ _ (ha (i+1)) _ hb n hn hl⟩

end
end Om
