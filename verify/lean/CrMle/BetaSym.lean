import CrMle.Baker
import CrMle.Strict

/-!
# Symmetric Beta samples have no tie (M10, symmetric case)

If a dyadic sample in `(0, 1)` is reflection symmetric (`x ∘ σ = 1 - x` for a permutation `σ`),
the two mean logarithms agree, swapping the shapes preserves the likelihood, and uniqueness gives
`a = b`. A tie at either coordinate would make both shapes rational, which M10 excludes. No
hypothesis B is needed: only the digamma lemma, hence Baker's theorem.

`strict_alpha` and `strict_beta` give M12 for symmetric samples on that basis.
-/

open Real Finset
open CrMle.BetaModel

namespace CrMle.BetaSym

variable {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (h0 : ∀ i, 0 < (q i : ℝ))
  (h1 : ∀ i, (q i : ℝ) < 1) (hd : ∀ i, ∃ N : ℕ, ∃ e : ℤ, (q i : ℝ) = N * 2 ^ e)
  (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, (q (σ i) : ℝ) = 1 - q i)

include hσ in
omit h0 h1 hd in
theorem meanM_eq : meanM (fun i => (q i : ℝ)) = meanL (fun i => (q i : ℝ)) := by
  unfold meanM meanL
  congr 1
  rw [← Equiv.sum_comp σ (fun i => log (q i : ℝ))]
  exact sum_congr rfl fun i _ => by rw [hσ]

include hn h0 h1 hd hσ

/-- Symmetric samples: the two shapes are equal and neither is rational. -/
theorem symmetric_no_tie (hM7 : Ties.DigammaLemma) {a b : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) a b) : a = b ∧ ∀ c : ℚ, a ≠ c ∧ b ≠ c := by
  have hmax := (isMLE_iff_isMax hn).mp hmle
  rw [meanM_eq q σ hσ] at hmax
  have hab : a = b := (isMax_unique _ _ hmax (Strict.isMax_swap hmax)).1
  subst hab
  refine ⟨rfl, fun c => ?_⟩
  have hc : a ≠ c := fun hac => by
    rw [hac] at hmle
    exact Ties.beta_not_both_rational hn q h0 h1 hM7 hd hmle
  exact ⟨hc, hc⟩

/-- The same from Baker's theorem. -/
theorem symmetric_no_tie_baker (hB : Baker.BakerTheorem) {a b : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) a b) : a = b ∧ ∀ c : ℚ, a ≠ c ∧ b ≠ c :=
  symmetric_no_tie hn q h0 h1 hd σ hσ (Baker.digammaLemma hB) hmle

/-! ### M12 for symmetric samples, without hypothesis B -/

variable (f : Format) {T : ℕ → Set ℝ} {lu hu lv hv : ℕ → ℝ → ℝ → ℝ}

theorem no_mid (hB : Baker.BakerTheorem) {α β : ℝ} (hmle : IsMLE (fun i => (q i : ℝ)) α β)
    (k : ℕ) : f.mid k ≠ α ∧ f.mid k ≠ β := by
  have h := (symmetric_no_tie_baker hn q h0 h1 hd σ hσ hB hmle).2 (Strict.midQ f k)
  rw [Strict.midQ_cast] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The strict search for the first shape of a symmetric sample terminates, from Baker. -/
theorem strict_alpha (hB : Baker.BakerTheorem) {α β : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) α β) (hT : ∀ p, T p ⊆ Set.Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Set.Icc y₁ y₂, ∀ᶠ p in Filter.atTop, y ∈ T p)
    (hencu : ∀ p s y, lu p s y ≤ F (meanL fun i => (q i : ℝ)) s y ∧
      F (meanL fun i => (q i : ℝ)) s y ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ H (meanM fun i => (q i : ℝ)) s y ∧
      H (meanM fun i => (q i : ℝ)) s y ≤ hv p s y)
    (hconvu : ∀ s y, Filter.Tendsto (fun p => hu p s y - lu p s y) Filter.atTop (nhds 0))
    (hconvv : ∀ s y, Filter.Tendsto (fun p => hv p s y - lv p s y) Filter.atTop (nhds 0)) :
    let sign := fun p k (m : Bool) => if m then Strict.pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ r < p, f.locate false (sign r) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE α k :=
  Strict.beta_alpha f ((isMLE_iff_isMax hn).mp hmle) hT hdense hencu hencv hconvu hconvv
    fun k _ => (no_mid hn q h0 h1 hd σ hσ f hB hmle k).1

/-- The strict search for the second shape of a symmetric sample terminates, from Baker. -/
theorem strict_beta (hB : Baker.BakerTheorem) {α β : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) α β) (hT : ∀ p, T p ⊆ Set.Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Set.Icc y₁ y₂, ∀ᶠ p in Filter.atTop, y ∈ T p)
    (hencu : ∀ p s y, lu p s y ≤ F (meanL fun i => (q i : ℝ)) y s ∧
      F (meanL fun i => (q i : ℝ)) y s ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ H (meanM fun i => (q i : ℝ)) y s ∧
      H (meanM fun i => (q i : ℝ)) y s ≤ hv p s y)
    (hconvu : ∀ s y, Filter.Tendsto (fun p => hu p s y - lu p s y) Filter.atTop (nhds 0))
    (hconvv : ∀ s y, Filter.Tendsto (fun p => hv p s y - lv p s y) Filter.atTop (nhds 0)) :
    let sign := fun p k (m : Bool) => if m then Strict.pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ r < p, f.locate false (sign r) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE β k :=
  Strict.beta_beta f ((isMLE_iff_isMax hn).mp hmle) hT hdense hencu hencv hconvu hconvv
    fun k _ => (no_mid hn q h0 h1 hd σ hσ f hB hmle k).2

end CrMle.BetaSym
