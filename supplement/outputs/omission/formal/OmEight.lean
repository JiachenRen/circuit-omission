import OmShortSearch

/- Substitution of the seven short-quantifier levels. At the bottom
   enumerate the actual guess length, without further power-of-two padding.
   An inner response provider may be chosen independently at each level. -/
namespace Om
open ListSearch Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 1500
set_option exponentiation.threshold 1024

abbrev Ver (l : ℕ) := Word (2^l) → Bool
abbrev Inner (l : ℕ) := Fin 7 → Ver (resize l) → Responses (resize l)

def legalFor (l : ℕ) (hl : 512 ≤ l) (p : Ver l) (e : Responses l) :=
  ∀ t, Fits (2^l) (Fintype.card (Small l)) t → ∀ c U A, U.card = block l →
    Legal (query (slots l hl) (batch (ordering l) (remaining p t)) c
      (hashReport (space l) U A)) (e t c U A)

def brute (b : ℕ) : Dispatch b :=
  fun _ p => (univ.filter fun x => p x = true).card != 0

theorem brute_exact (b d : ℕ) : correctTo (brute b) d := by
  intro i _ p
  simp [brute,← Finset.nonempty_iff_ne_empty,Finset.Nonempty]

theorem bottom_count (l : ℕ) (hl : 2^512 ≤ l) :
    (univ : Finset (Word (guess (resize l)))).card ≤ 2^l := by
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  exact Nat.pow_le_pow_right (by decide) (shrink_twice l hl)

theorem inner_scale (l : ℕ) (hl : 2^512 ≤ l) : 512 ≤ resize l := by
  have h : 512 ≤ Nat.log 2 l := by
    by_contra! low
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
    exact (not_lt_of_ge hl) (hu.trans_le (Nat.pow_le_pow_right (by decide) low))
  rw [resize]
  omega

def plug (l : ℕ) (E : Inner l) : Dispatch (guess l) :=
  fun i p => if hi : i < 7 then
    let v := trial (shrink_once l) p 0 (fun _ => false)
    interp (brute _) (program (resize l) v (E ⟨i,hi⟩ v))
  else false

theorem plug_exact (l : ℕ) (hl : 2^512 ≤ l) (E : Inner l)
    (he : ∀ i v, legalFor (resize l) (inner_scale l hl) v (E i v)) :
    correctTo (plug l E) 7 := by
  intro i hi p
  let v := trial (shrink_once l) p 0 (fun _ => false)
  have hs := inner_scale l hl
  rw [plug,dif_pos hi]
  change interp (brute _) (program (resize l) v (E ⟨i,hi⟩ v)) = true ↔ _
  rw [program_eq _ hs _ (brute_exact _ _),history_decides _ hs _ _ (he _ _)]
  rw [show v = trial (shrink_once l) p 0 (fun _ => false) from rfl,trial_exact]
  simp [agrees]

def nested (l : ℕ) (p : Ver l) (e : Responses l) (E : Inner l) :=
  if 2^512 ≤ l then interp (plug l E) (program l p e) else brute _ 0 p

theorem nested_exact (l : ℕ) (p : Ver l) (e : Responses l) (E : Inner l)
    (ho : ∀ h, legalFor l h p e)
    (he : ∀ h i v, legalFor (resize l) h v (E i v)) :
    nested l p e E = true ↔ ∃ x, p x = true := by
  rw [nested]
  split
  · rename_i hl
    have h : 512 ≤ l := (by norm_num : 512 ≤ 2^512).trans hl
    rw [program_eq _ h _ (plug_exact l hl E (he _)),history_decides _ h _ _ (ho h)]
  · exact brute_exact _ 1 0 (by decide) _

def nestedWitness {n l : ℕ} (hn : n ≤ 2^l) (φ : Word n → Bool)
    (e : PrefixReplies n l) (E : ℕ → Word n → Inner l) :=
  prefixScan (fun k x => nested l (trial hn φ k x) (e k x) (E k x)) n

theorem nested_witness {n l : ℕ} (hn : n ≤ 2^l) (φ : Word n → Bool)
    (e : PrefixReplies n l) (E : ℕ → Word n → Inner l)
    (ho : ∀ k, k ≤ n → ∀ x h, legalFor l h (trial hn φ k x) (e k x))
    (he : ∀ k, k ≤ n → ∀ x h i v, legalFor (resize l) h v (E k x i v)) :
    φ (nestedWitness hn φ e E) = true ↔ ∃ y, φ y = true := by
  apply scan_exact
  intro k hk x
  exact (nested_exact _ _ _ _ (ho k hk x) (he k hk x)).trans (trial_exact hn φ k x)

end
end Om
