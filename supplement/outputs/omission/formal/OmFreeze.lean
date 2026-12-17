import OmFootprint
import OmStage

/- Finite-extension invariant and one diagonal stage. The capping cost is
   charged on the full net, not on its number of free inputs. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1750000

abbrev Table := Menu Description.r
abbrev Address := Port Point Description.r

def spanQ : Address → ℕ
  | .inl u => u.1
  | .inr ⟨c,_⟩ => sizeD c

structure TestQ where
  dim : ℕ
  x : Fin dim → ℂ
  norm : mass x = 1
  rounds : List (RoundQ (Fin dim) Address)
  accept : Finset (Fin dim)

def chance (M : TestQ) (a : Tape) (y : Table) :=
  prob M.accept (qrun M.x (joined a y) M.rounds)

def boundedQ (M : TestQ) (k : ℕ) :=
  M.rounds.length ≤ k ∧ ∀ r ∈ M.rounds, ∀ i, spanQ (r.port.addr i) ≤ k

theorem stable_run {I : Type} [Fintype I] (rs : List (RoundQ I Address)) (x : I → ℂ)
    (f g : Address → Bool) (h : ∀ r ∈ rs, ∀ i, f (r.port.addr i) = g (r.port.addr i)) :
    qrun x f rs = qrun x g rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hw : wire r.port f = wire r.port g := by
      funext i
      rw [wire,wire,h _ (by simp) i]
    rw [qrun,qrun,ih (fun t ht => h t (by simp [ht]))]
    apply congrArg r.gate
    funext i
    exact congrArg (qrun x g rs) (congrFun hw i)

def agreeTo (k : ℕ) (a a' : Tape) (y y' : Table) :=
  (∀ p : Point, p.1 ≤ k → a' p = a p) ∧ ∀ c, sizeD c ≤ k → y' c = y c

theorem stable_chance {M : TestQ} {k} (hb : boundedQ M k) {a a' : Tape} {y y' : Table}
    (h : agreeTo k a a' y y') : chance M a' y' = chance M a y := by
  apply congrArg (prob M.accept)
  apply stable_run
  intro r hr i
  have hh : ∀ p : Address, spanQ p ≤ k → joined a' y' p = joined a y p := by
    rintro (p|⟨c,j⟩) hp
    · exact h.1 p hp
    · simp only [joined,h.2 c hp]
  exact hh _ (hb.2 r hr i)

def sparse (a : Tape) := ∀ n (x y : Word n), a ⟨n,x⟩ = true → a ⟨n,y⟩ = true → x = y

def lose (M : TestQ) (n : ℕ) (a : Tape) (y : Table) :=
  ((∀ u : Word n, a ⟨n,u⟩ = false) ∧ 1/2 ≤ chance M a y) ∨
  ((∃ u : Word n, a ⟨n,u⟩ = true) ∧ chance M a y < 2/3)

def strongLoss (M : TestQ) (n : ℕ) (a : Tape) (y : Table) :=
  ((∀ u : Word n, a ⟨n,u⟩ = false) ∧ 13/24 ≤ chance M a y) ∨
  ((∃ u : Word n, a ⟨n,u⟩ = true) ∧ chance M a y < 5/8)

theorem loss_of_strong {M : TestQ} {n : ℕ} {a : Tape} {y : Table} (h : strongLoss M n a y) :
    lose M n a y := by
  rcases h with ⟨z,t⟩|⟨z,t⟩
  · exact Or.inl ⟨z,by linarith⟩
  · exact Or.inr ⟨z,by linarith⟩

structure RecordQ where
  cut : ℕ
  a : Tape
  y : Table
  thin : sparse a
  blank : ∀ p : Point, cut < p.1 → a p = false
  ok : ∀ c, sizeD c ≤ cut → Legal (valueD a c) (y c)

theorem extend_stage (R : RecordQ) (b n m : ℕ) (hn : R.cut < n) (scale : SmallStage n b m)
    (hb : 1 ≤ b) (M : TestQ) (clock : boundedQ M (n^b)) :
    ∃ S : RecordQ, S.cut = n^b ∧ agreeTo R.cut R.a S.a R.y S.y ∧ strongLoss M n S.a S.y := by
  have le : n ≤ n^b := Nat.le_self_pow (by omega) _
  have stable (u : Word n) (p : Point) (hp : p.1 ≤ R.cut) : spike R.a u p = R.a p := by
    rw [spike,if_neg]
    rintro rfl
    exact (not_le_of_gt hn) hp
  let alt (u : Word n) (c : Description) :=
    if sizeD c ≤ n^b then valueD (spike R.a u) c else valueD R.a c
  let reach (c : Description) (x : Word c.r) :=
    if sizeD c ≤ n^b then hitsAt R.a n c x else ∅
  have old (c : Description) (h : sizeD c ≤ R.cut) :
      Legal (valueD R.a c) (R.y c) ∧ ∀ u, Legal (alt u c) (R.y c) := by
    refine ⟨R.ok c h,fun u => ?_⟩
    rw [show alt u c = valueD R.a c from by
      dsimp [alt]
      rw [stable_value R.a (spike R.a u) c (fun p hp => stable u p (hp.trans h)),ite_self]]
    exact R.ok c h
  have one (i : Point) : (univ.filter fun u : Word n => spike R.a u i ≠ R.a i).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have eqn (w : Word n) (hw : spike R.a w i ≠ R.a i) : i = ⟨n,w⟩ := by
      by_contra h
      exact hw (if_neg h)
    simpa using (eqn u (mem_filter.mp hu).2).symm.trans (eqn v (mem_filter.mp hv).2)
  have cap (c : Description) (x : Word c.r) : (reach c x).card ≤ n^b := by
    dsimp [reach]
    split
    · exact (hits_bound ..).trans (by assumption)
    · simp
  have same (c : Description) (x : Word c.r) (u : Word n) (h : u ∉ reach c x) :
      alt u c x = valueD R.a c x := by
    dsimp [alt]
    split
    · rename_i hc
      exact hits_same R.a u c x (by simpa [reach,hc] using h)
    · rfl
  rcases defeat n b m scale Description.r R.a (spike R.a) (valueD R.a) alt one reach cap same
    (fun c => sizeD c ≤ R.cut) R.y old M.x M.norm M.rounds M.accept clock.1 with
    ⟨y,hy,err⟩ | ⟨u,y,hy,err⟩
  · let S : RecordQ := ⟨n^b,R.a,y,R.thin,fun p hp => R.blank p (by omega),fun c _ => (hy c).1⟩
    exact ⟨S,rfl,⟨fun _ _ => rfl,fun c => (hy c).2⟩,Or.inl ⟨fun v => R.blank _ hn,err⟩⟩
  · have thin : sparse (spike R.a u) := by
      intro l v w hv hw
      by_cases hl : l ≤ R.cut
      · exact R.thin l v w ((stable u _ hl).symm.trans hv) ((stable u _ hl).symm.trans hw)
      · have h (z : Word l) := R.blank ⟨l,z⟩ (lt_of_not_ge hl)
        have pos (z : Word l) (hz : spike R.a u ⟨l,z⟩ = true) : (⟨l,z⟩ : Point) = ⟨n,u⟩ := by
          by_contra hne
          rw [spike,if_neg hne,h] at hz
          contradiction
        simpa using (pos v hv).trans (pos w hw).symm
    have blank (p : Point) (hp : n^b < p.1) : spike R.a u p = false := by
      rw [spike,if_neg,R.blank p (by omega)]
      rintro rfl
      exact (not_le_of_gt hp) le
    have ok (c) (hc : sizeD c ≤ n^b) : Legal (valueD (spike R.a u) c) (y c) := by
      simpa [alt,hc] using (hy c).1
    let S : RecordQ := ⟨n^b,spike R.a u,y,thin,blank,ok⟩
    exact ⟨S,rfl,⟨stable u,fun c => (hy c).2⟩,Or.inr ⟨⟨u,by change spike R.a u _ = true; simp [spike]⟩,err⟩⟩

end
end Om
