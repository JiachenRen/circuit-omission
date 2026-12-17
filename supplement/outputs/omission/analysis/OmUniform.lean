import OmLinker

namespace Om
open ListSearch Finset
open scoped Classical
set_option maxHeartbeats 1250000
set_option maxRecDepth 2200
set_option exponentiation.threshold 1024
set_option linter.unusedSectionVars false
variable {l n t : ℕ}
noncomputable section
variable {R : Type} [Fintype R] {a : Oracle}

/- Seven successive uses of the same linker. The successive arguments
   are bit libraries for the two fixed instructions and omission services.
   None can specify or choose a verifier. -/
def installSeven {S : Setting n l R a t} (init : Shelf S 0)
    (first : Next init)
    (second : Next (addStage init first))
    (third : Next (addStage _ second))
    (fourth : Next (addStage _ third))
    (fifth : Next (addStage _ fourth))
    (sixth : Next (addStage _ fifth))
    (last : Next (addStage _ sixth)) : Shelf S 7 :=
  addStage _ last

variable (S : Setting n l R a t) (H : Shelf S 7)

def generatedTest (v : Fin 8 → R) (k : ℕ) (x : Word n) :=
  if h : k ≤ n then
    let y : Boundary n := (⟨k,Nat.lt_succ_of_le h⟩, x)
    ticketSearch (issued (installDriver S H.bank v y))
  else false

theorem generated_prefix (v : Fin 8 → R) (k : ℕ) (hk : k ≤ n) (x : Word n) :
    ∃ cost, Metered H.bank S.hl v S.D S.A
      (program l (trial S.hn (fun y => ev a S.top.prev S.C y 0) k x)
        (compiledAnswers S.top (enough S.hl) (restrictions S.hn S.C k x) (v 0)))
      (generatedTest S H v k x) cost := by
  rw [generatedTest,dif_pos hk]
  exact as_metered _ (driver_matches S H v (⟨k,Nat.lt_succ_of_le hk⟩,x)) (driver_done _)

/-- Only the accounting witness is existential. The decision function and
    every parameterized verifier are fixed before its introduction. -/
theorem generated_realization :
    ∃ pay, Realization S.top H.bank S.hl S.hn S.C S.D S.A (generatedTest S H) pay := by
  refine ⟨(fun v k x => if hk : k ≤ n then (generated_prefix S H v k hk x).choose else 0),?_⟩
  intro v k hk x
  dsimp only
  rw [dif_pos hk]
  exact (generated_prefix S H v k hk x).choose_spec

theorem generated_exact (ok : capacity S.top (prefixCost (2^l) n (cost S.C)))
    (v : Fin 8 → R) (good : allGood S.top H.bank v) (k : ℕ) (hk : k ≤ n) (x : Word n) :
    generatedTest S H v k x = true ↔
      ∃ y, trial S.hn (fun z => ev a S.top.prev S.C z 0) k x y = true := by
  have f := build_ok S.top (enough S.hl) _ ok _ _ (prefix_cost S.hn S.C k x)
    (trial_net a S.top.prev S.hn S.C k x)
  have hg : ¬violates (stage S.top) (v 0) := by
    intro bad
    exact good ⟨0,by simpa [priorCoins,schedule] using bad⟩
  have he := compiled_legal S.top (enough S.hl) _ _ f (v 0) hg
  obtain ⟨s,hs⟩ := generated_prefix S H v k hk x
  rw [metered_exact S.top H.bank S.hl v good _ _ _ hs,
    program_eq _ (enough S.hl) _ (brute_exact _ _),restrictions,history_decides _ (enough S.hl) _ _ he]

theorem generated_search [DecidableEq R]
    (ok : capacity S.top (prefixCost (2^l) n (cost S.C))) :
    ∃ pay, Realization S.top H.bank S.hl S.hn S.C S.D S.A (generatedTest S H) pay ∧
      (∀ v, scanWork S.A (generatedTest S H v) (pay v) n ≤ (n+1)*(S.A+price l S.D S.A)) ∧
      2^t * (univ.filter fun v : Fin 8 → R =>
        ¬ (ev a S.top.prev S.C (prefixScan (generatedTest S H v) n) 0 = true ↔
          ∃ y, ev a S.top.prev S.C y 0 = true)).card ≤ Fintype.card R ^ 8 := by
  obtain ⟨pay,h⟩ := generated_realization S H
  exact ⟨pay,h,metered_search S.top H.bank S.hl S.hn S.C _ _ _ _ ok h⟩

/-- Actual description after specializing the ticket. It cannot see a
    tape, an answer, or the word on which the verifier will be tested. -/
def verifierNet (α : Alphabet l) (hl : 512 ≤ l) (x : Boundary n) {d : ℕ}
    (q : Ticket l d) : Net (2^resize l) 1 :=
  buildShort l (specialize (verifierCPU n l) (packQuery α hl x q))

theorem verifier_semantics (v : Fin 8 → R) (x : Boundary n) {d : ℕ}
    (q : Ticket l d) (w : Word (2^resize l)) :
    let i := (⟨d,ticket_levels q⟩ : Fin 7)
    let M := H.bank (priorCoins v i.succ)
    ev a M.prev (verifierNet S.α (enough S.hl) x q) w 0 =
      padShort l (bodyValue S.α (original S x) (censusAt S (v 0) x)
        (issued (installDriver S H.bank v x)) q) w := by
  intro i M
  apply short_clock_exact _ _ _ _ _
  intro z
  rw [specialize_ok]
  exact (driver_matches S H v x).2 q z

end
end Om
