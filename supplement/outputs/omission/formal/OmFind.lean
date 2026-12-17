import OmMeter

/- Realize the existence proof for a stage by exhaustive search.
   The routine takes binary oracles and a meter, never a proof witness. -/
namespace Om
open ListSearch
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 1650

def candidatesQ (k : ℕ) : List Page := (allTapes k).product (allTables k)

def winQ (d k n : ℕ) (g : Meter) (w z : Page) :=
  guardThin k z.1 && obey k z && extendsPage d w z && vote g n z

def findPage (d k n : ℕ) (g : Meter) (w : Page) :=
  firstGood w (winQ d k n g w) (candidatesQ k)

theorem complete_page (M : ClockQ) (g : Meter) (hg : accurate M g) (R : RecordQ)
    (k n : ℕ) (hn : n ≤ k) (hd : R.cut < n) (hb : boundedQ (M.tests n) k)
    (S : RecordQ) (hk : S.cut = k) (ha : agreesQ R S.a S.y)
    (hs : strongLoss (M.tests n) n S.a S.y) :
    ∃ z ∈ candidatesQ k, winQ R.cut k n g (R.a,R.y) z = true := by
  obtain ⟨a,hf,he⟩ := tapes_cover k S.a
  have eq : a = S.a := by
    funext p
    by_cases hp : p.1 ≤ k
    · exact he p hp
    · rw [tapes_blank _ _ hf _ (by omega),S.blank _ (by omega)]
  subst a
  obtain ⟨y,hy,hy'⟩ := tables_cover k S.y
  have stable := stable_chance hb (a := S.a) (a' := S.a) (y := S.y) (y' := y)
    ⟨fun _ _ => rfl,hy'⟩
  have hsy : strongLoss (M.tests n) n S.a y := by
    rw [strongLoss,stable]
    exact hs
  refine ⟨(S.a,y),List.mem_product.mpr ⟨hf,hy⟩,?_⟩
  simp only [winQ,Bool.and_eq_true,thin_iff k _ hf,obey_iff,extends_iff]
  refine ⟨⟨⟨S.thin,?_⟩,ha.1,?_⟩,vote_complete hg n _ hsy⟩
  · intro c hc
    rw [hy' c hc]
    exact S.ok c (by omega)
  · intro c hc
    exact (hy' c (by omega)).trans (ha.2 c hc)

def pageAt (R : RecordQ) := (R.a,R.y)

theorem find_spec (M : ClockQ) (g : Meter) (hg : accurate M g) (R : RecordQ)
    (n m : ℕ) (hn : max R.cut M.start < n) (scale : SmallStage n M.exp m) :
    let k := n^M.exp
    let z := findPage R.cut k n g (pageAt R)
    sparse z.1 ∧ (∀ p : Point, k < p.1 → z.1 p = false) ∧
    (∀ c, sizeD c ≤ k → Legal (valueD z.1 c) (z.2 c)) ∧ agreesQ R z.1 z.2 ∧
      lose (M.tests n) n z.1 z.2 := by
  intro k z
  obtain ⟨hd,ht⟩ := max_lt_iff.mp hn
  have hb := M.bound n ht
  have hn' : n ≤ k := Nat.le_self_pow (by have := M.pos; omega : M.exp ≠ 0) n
  obtain ⟨S,hk,ha,hs⟩ := extend_stage R _ n m hd scale M.pos (M.tests n) hb
  have hw : z ∈ candidatesQ k ∧ winQ R.cut k n g (pageAt R) z = true :=
    first_spec _ _ _ (complete_page M g hg R k n hn' hd hb S hk ha hs)
  have hu : z.1 ∈ allTapes k := (List.mem_product.mp hw.1).1
  have he := hw.2
  simp only [winQ,Bool.and_eq_true,thin_iff _ _ hu,obey_iff,extends_iff] at he
  exact ⟨he.1.1.1,tapes_blank k z.1 hu,he.1.1.2,he.1.2,vote_sound hg n z he.2⟩

def startPage : Page := (fun _ => false,fun _ _ => 0)

def initial : RecordQ :=
  ⟨0,startPage.1,startPage.2,by simp [sparse,startPage],fun _ _ => rfl,by
    intro c h
    have pos {n k} (C : Net n k) : 0 < cost C := by cases C <;> simp only [cost] <;> omega
    exact False.elim ((not_le_of_gt (pos c.net)) h)⟩

end
end Om
