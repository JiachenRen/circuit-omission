import OmSteps

/- The smaller verifier is presented as a register program on exactly
   the short word, and the padding and circuit construction are automatic.
   The code and its time/space bounds remain inputs at this boundary. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 1800
set_option exponentiation.threshold 1024
variable {n l t : ℕ} {R : Type} [Fintype R] {a : Oracle}

theorem capacity_le {P : Layer l R a t} {u v : ℕ} (h : capacity P v) (hu : u ≤ v) :
    capacity P u := by
  obtain ⟨h1,h2⟩ := h
  refine ⟨?_,h2⟩
  rw [checkCost] at h1 ⊢
  omega

abbrev Factory (l : ℕ) (R : Type) :=
  Fin 7 → Ver (resize l) → List R → Engine (guess l)

def clockCost (l w t : ℕ) :=
  prefixCost (2^resize l) (guess l) (engineCost (guess l) w t)

def buildShort (l : ℕ) (p : Engine (guess l)) : Net (2^resize l) 1 :=
  trialNet (shrink_once l) (compileEngine p) 0 (fun _ => false)

theorem short_clock_exact (l : ℕ) (p : Engine (guess l)) (a b : Oracle)
    (f : Word (guess l) → Bool) (hp : ∀ x, execute a b p x = f x) :
    ∀ z, ev a b (buildShort l p) z 0 = padShort l f z := by
  intro z
  rw [buildShort,trial_net]
  simp only [engine_exact,hp,padShort]

theorem short_clock_size (l : ℕ) (p : Engine (guess l)) :
    cost (buildShort l p) ≤ clockCost l p.width p.ticks := by
  apply (prefix_cost ..).trans
  simp only [clockCost,prefixCost]
  have := engine_cost p
  omega

theorem poly_clock {l w t : ℕ → ℕ} (hl : ∀ i, 512 ≤ l i)
    (hn : Poly (fun i => 2^l i)) (hw : Poly w) (ht : Poly t) :
    Poly (fun i => clockCost (l i) (w i) (t i)) := by
  have h := resize_poly hl hn
  have hg := Poly.bound (fun i => shrink_once (l i)) h
  exact poly_prefix h hg (engine_poly hg hw ht)

def makeCircuits (P : Factory l R) : SubVerifier l R :=
  fun i v h => buildShort l (P i v h)

variable (Top : Layer l R a t) (Lo : List R → Layer (resize l) R a t)

def ticking (P : Factory l R) (v : Fin 8 → R) : DomainS (guess l) :=
  fun i f => ∀ hi : i < 7,
    let j := (⟨i,hi⟩ : Fin 7)
    let h := priorCoins v j.succ
    let p := P j (padShort l f) h
    capacity (Lo h) (clockCost l p.width p.ticks) ∧
    ∀ x, execute a (Lo h).prev p x = f x

def scheduled (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1)
    (P : Factory l R) (v : Fin 8 → R) (k : ℕ) (x : Word n) :=
  stays (brute _) (ticking Lo P v)
    (program l (trial hn (fun y => ev a Top.prev C y 0) k x)
      (compiledAnswers Top (enough hl) (restrictions hn C k x) (v 0)))

theorem scheduled_ok (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1)
    (P : Factory l R) (v : Fin 8 → R) (k : ℕ) (x : Word n)
    (h : scheduled Top Lo hl hn C P v k x) :
    reaches Top Lo hl hn C (makeCircuits P) v k x := by
  refine stays_mono _ ?_ _ h
  intro i f hf hi
  obtain ⟨hc,he⟩ := hf hi
  exact ⟨capacity_le hc (short_clock_size _ _),short_clock_exact _ _ _ _ _ he⟩

theorem clocked_search [DecidableEq R] (hl : 2^512 ≤ l) (hn : n ≤ 2^l) (C : Net n 1)
    (P : ℕ → Word n → Factory l R)
    (ho : capacity Top (prefixCost (2^l) n (cost C)))
    (hs : ∀ v k, k ≤ n → ∀ x, scheduled Top Lo hl hn C (P k x) v k x) :
    2^t * (univ.filter fun v : Fin 8 → R =>
      ¬ (ev a Top.prev C (runNet Top Lo hl hn C (fun k x => makeCircuits (P k x)) v) 0 = true ↔
        ∃ y, ev a Top.prev C y 0 = true)).card ≤ Fintype.card R ^ 8 :=
  net_scan_error Top Lo hl hn C _ ho (fun v k hk x =>
    scheduled_ok Top Lo hl hn C (P k x) v k x (hs v k hk x))

end
end Om
