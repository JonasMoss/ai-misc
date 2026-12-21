import CrMle.Ties

/-!
# Termination of the strict search (claim M12)

The strict reference searches with `locate` (never on a last pass) and retries at higher
precision whenever a pass is inconclusive. This file proves that it terminates with the
round-to-nearest-even word in an idealized model: pass `p` evaluates enclosures that are
exact as `p → ∞`, and no midpoint is the estimate.

* `strict_terminates`: for oracles indexed by the pass, each sound and each eventually
  decisive at every midpoint other than the estimate, a first conclusive pass exists and
  returns the round-to-nearest-even word.
* `residual_terminates`: oracles that read the sign of converging enclosures of a strictly
  decreasing residual qualify. `gamma_shape`, `gamma_rate`, `gamma_scale` apply it to the
  Gamma searches. Their no-tie premise is claim M9; `CrMle.GammaTie` discharges it under hypothesis G.
* `witness_pos`, `witness_neg`: at every Beta shape other than the MLE's, an interval of
  trial points has strict common score signs.
* `pair_terminates`, `beta_alpha`, `beta_beta`: the Beta searches, whose oracle answers when
  converging enclosures of both scores agree in sign at a trial point of pass `p`. The trial
  sets need only reach every interval eventually; the finite dyadic grids `grid` do
  (`grid_finite`, `grid_dense`).
* `beta_alpha_B`, `beta_beta_B`: for dyadic samples, the no-tie premise discharged by claim
  M11 (`Ties.beta_no_tie`), so the Beta searches terminate under hypothesis B and the
  digamma lemma.
-/

open Real Set Filter Topology

namespace CrMle.Format

variable (f : Format)

/-- Without a last pass, `locate` never answers faithfully. -/
theorem locate_ne_faithful {sign : ℕ → Bool → ℤ} (l h k : ℕ) :
    f.locate false sign l h ≠ some (k, false) := by
  induction hd : h - l using Nat.strong_induction_on generalizing l h with
  | _ d ih =>
  rw [locate]
  split_ifs with hlt h1 h2 h3
  · exact ih (h - (l + (h - l) / 2 + 1)) (by omega) _ h rfl
  · exact ih (l + (h - l) / 2 - l) (by omega) l _ rfl
  · simp at h3
  · simp
  · simp

/-- Strict signs at the midpoints below `H` give a nearest answer on any range below `H`. -/
theorem locate_decisive_lt {sign : ℕ → Bool → ℤ} {last : Bool} {H : ℕ}
    (hdec : ∀ j < H, sign j true ≠ 0) (l h : ℕ) (hh : h ≤ H) :
    ∃ k, f.locate last sign l h = some (k, true) := by
  induction hd : h - l using Nat.strong_induction_on generalizing l h with
  | _ d ih =>
  rw [locate]
  split_ifs with hlt h1 h2
  · exact ih (h - (l + (h - l) / 2 + 1)) (by omega) _ h hh rfl
  · exact ih (l + (h - l) / 2 - l) (by omega) l _ (by omega) rfl
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) (hdec _ (by omega))
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) (hdec _ (by omega))
  · exact ⟨l, rfl⟩

/-- M12, generic form. Pass `p` uses the oracle `sign p`. If every oracle is sound and, at
every midpoint other than the estimate, the oracles are eventually decisive, then with no
midpoint equal to the estimate there is a first conclusive pass, and it returns the
round-to-nearest-even word. -/
theorem strict_terminates {x : ℝ} (hx : 0 < x) {sign : ℕ → ℕ → Bool → ℤ}
    (hs : ∀ p, f.SignSound x (sign p))
    (hdec : ∀ k < f.inf, f.mid k ≠ x → ∀ᶠ p in atTop, sign p k true ≠ 0)
    (hnotie : ∀ k < f.inf, f.mid k ≠ x) :
    ∃ p k, (∀ q < p, f.locate false (sign q) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE x k := by
  have hall : ∀ᶠ p in atTop, ∀ k ∈ Finset.range f.inf, sign p k true ≠ 0 :=
    (Filter.eventually_all_finset _).mpr fun k hk =>
      hdec k (Finset.mem_range.mp hk) (hnotie k (Finset.mem_range.mp hk))
  obtain ⟨P, hP⟩ := eventually_atTop.mp hall
  have hex : ∃ p, (f.locate false (sign p) 0 f.inf).isSome := by
    obtain ⟨k, hk⟩ := f.locate_decisive_lt (last := false)
      (fun j hj => hP P le_rfl j (Finset.mem_range.mpr hj)) 0 f.inf le_rfl
    exact ⟨P, by simp [hk]⟩
  classical
  refine ⟨Nat.find hex, ?_⟩
  have hmin : ∀ q < Nat.find hex, f.locate false (sign q) 0 f.inf = none := fun q hq => by
    have := Nat.find_min hex hq
    simpa using this
  obtain ⟨⟨k, b⟩, hkb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  cases b with
  | false => exact absurd hkb (f.locate_ne_faithful 0 f.inf k)
  | true =>
    exact ⟨k, hmin, hkb, (f.locate_sound hx (hs _) hkb).1 rfl⟩

/-- The sign that an enclosure `[lo, hi]` certifies: nonzero only when it excludes zero. -/
noncomputable def encSign (lo hi : ℝ) : ℤ := by
  classical exact if 0 < lo then 1 else if hi < 0 then -1 else 0

/-- The idealized residual oracle of pass `p`: the sign of an enclosure at each midpoint. -/
noncomputable def encOracle (lo hi : ℕ → ℝ → ℝ) (p k : ℕ) (m : Bool) : ℤ :=
  if m then encSign (lo p (f.mid k)) (hi p (f.mid k)) else 0

theorem encSign_pos {lo hi : ℝ} (h : 0 < encSign lo hi) : 0 < lo := by
  unfold encSign at h; split_ifs at h with h1 h2 <;> simp_all

theorem encSign_neg {lo hi : ℝ} (h : encSign lo hi < 0) : hi < 0 := by
  unfold encSign at h; split_ifs at h with h1 h2 <;> simp_all

/-- M12 for a strictly decreasing residual with converging enclosures. -/
theorem residual_terminates {r : ℝ → ℝ} {x : ℝ} (hr : StrictAntiOn r (Ioi 0)) (hx : 0 < x)
    (hroot : r x = 0) {lo hi : ℕ → ℝ → ℝ} (henc : ∀ p z, lo p z ≤ r z ∧ r z ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0))
    (hnotie : ∀ k < f.inf, f.mid k ≠ x) :
    ∃ p k, (∀ q < p, f.locate false (f.encOracle lo hi q) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE x k := by
  refine f.strict_terminates hx (fun p => ?_) (fun k _ hk => ?_) hnotie
  · refine f.signSound_of_residual hr hx hroot (fun k m hs _ => ?_) (fun k m hs => ?_)
    · cases m
      · simp [encOracle] at hs
      · have := encSign_pos hs
        simp only [point, ite_true]
        linarith [(henc p (f.mid k)).1]
    · cases m
      · simp [encOracle] at hs
      · have := encSign_neg hs
        simp only [point, ite_true]
        exact ⟨f.mid_pos k, by linarith [(henc p (f.mid k)).2]⟩
  · have hm := f.mid_pos k
    have hne : r (f.mid k) ≠ 0 := fun h0 =>
      hk (hr.injOn (show f.mid k ∈ Ioi 0 from hm) (show x ∈ Ioi 0 from hx) (by rw [h0, hroot]))
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · filter_upwards [(hconv (f.mid k)).eventually (gt_mem_nhds (by linarith : (0 : ℝ) < -r (f.mid k)))]
        with p hp
      have h1 := henc p (f.mid k)
      have : hi p (f.mid k) < 0 := by linarith
      have hl : ¬ 0 < lo p (f.mid k) := by linarith
      simp [encOracle, encSign, hl, this]
    · filter_upwards [(hconv (f.mid k)).eventually (gt_mem_nhds hpos)] with p hp
      have h1 := henc p (f.mid k)
      have : 0 < lo p (f.mid k) := by linarith
      simp [encOracle, encSign, this]

end CrMle.Format

namespace CrMle.Strict

open CrMle.Format

/-! ### Gamma -/

section Gamma
open CrMle.GammaModel

variable (f : Format) {a d m : ℝ} {lo hi : ℕ → ℝ → ℝ}

/-- M12 for the Gamma shape `a` (a root of `G a = d`), given converging enclosures of
`G - d` and no midpoint equal to `a` (claim M9, conditional on hypothesis G). -/
theorem gamma_shape (ha : 0 < a) (hroot : G a = d)
    (henc : ∀ p z, lo p z ≤ G z - d ∧ G z - d ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0))
    (hnotie : ∀ k < f.inf, f.mid k ≠ a) :
    ∃ p k, (∀ q < p, f.locate false (f.encOracle lo hi q) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE a k :=
  f.residual_terminates (shape_residual hroot).1 ha (shape_residual hroot).2 henc hconv hnotie

theorem gamma_rate (ha : 0 < a) (hroot : G a = d) (hm : 0 < m)
    (henc : ∀ p z, lo p z ≤ G (z * m) - d ∧ G (z * m) - d ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0))
    (hnotie : ∀ k < f.inf, f.mid k ≠ a / m) :
    ∃ p k, (∀ q < p, f.locate false (f.encOracle lo hi q) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE (a / m) k :=
  f.residual_terminates (rate_residual hroot hm).1 (by positivity) (rate_residual hroot hm).2
    henc hconv hnotie

theorem gamma_scale (ha : 0 < a) (hroot : G a = d) (hm : 0 < m)
    (henc : ∀ p z, lo p z ≤ d - G (m / z) ∧ d - G (m / z) ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0))
    (hnotie : ∀ k < f.inf, f.mid k ≠ m / a) :
    ∃ p k, (∀ q < p, f.locate false (f.encOracle lo hi q) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE (m / a) k :=
  f.residual_terminates (scale_residual hroot hm).1 (by positivity) (scale_residual hroot hm).2
    henc hconv hnotie

end Gamma

/-! ### Beta: a strict witness interval at every non-tie -/

section Beta
open CrMle.BetaModel

variable {L M α β : ℝ}

/-- An interval of trial points `y` on which both scores at `(s, y)` have the sign of `σ`. -/
def StrictWitness (L M s σ : ℝ) : Prop :=
  ∃ y₁ y₂, 0 < y₁ ∧ y₁ < y₂ ∧ ∀ y ∈ Icc y₁ y₂, 0 < σ * F L s y ∧ 0 < σ * H M s y

theorem hasDerivAt_F {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    HasDerivAt (fun y => log (Gamma (s + y)) + (L - psi s) * y) (F L s y) y := by
  have h1 := HasDerivAt.comp_const_add s y (logGamma_hasDerivAt (by positivity : 0 < s + y))
  exact (h1.add ((hasDerivAt_id y).const_mul (L - psi s))).congr_deriv (by simp [F]; ring)

theorem hasDerivAt_H {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    HasDerivAt (fun y => log (Gamma (s + y)) - log (Gamma y) + M * y) (H M s y) y := by
  have h1 := HasDerivAt.comp_const_add s y (logGamma_hasDerivAt (by positivity : 0 < s + y))
  exact ((h1.sub (logGamma_hasDerivAt hy)).add ((hasDerivAt_id y).const_mul M)).congr_deriv
    (by simp [H])

theorem hasDerivAt_D {s y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => log (Gamma y) + (L - M - psi s) * y) (F L s y - H M s y) y := by
  exact ((logGamma_hasDerivAt hy).add ((hasDerivAt_id y).const_mul (L - M - psi s))).congr_deriv
    (by simp [F, H]; ring)

/-- Darboux for `F` in its second argument. -/
theorem F_ivt {s a b c : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) (h1 : F L s a < c)
    (h2 : c < F L s b) : ∃ y ∈ Ioo a b, F L s y = c :=
  exists_hasDerivWithinAt_eq_of_gt_of_lt hab
    (fun y hy => (hasDerivAt_F hs (by linarith [hy.1])).hasDerivWithinAt) h1 h2

/-- Darboux for `H` in its second argument. -/
theorem H_ivt {s a b c : ℝ} (hs : 0 < s) (ha : 0 < a) (hab : a ≤ b) (h1 : c < H M s a)
    (h2 : H M s b < c) : ∃ y ∈ Ioo a b, H M s y = c :=
  exists_hasDerivWithinAt_eq_of_lt_of_gt hab
    (fun y hy => (hasDerivAt_H hs (by linarith [hy.1])).hasDerivWithinAt) h1 h2

/-- The equalizer: a trial point where the two scores agree. -/
theorem equalizer (s : ℝ) : ∃ y, 0 < y ∧ F L s y = H M s y := by
  set c := psi s - L + M
  set ya := exp (c - 1)
  set yb := 1 + exp (c + 1)
  have hya : 0 < ya := exp_pos _
  have hyb : 1 < yb := by have := exp_pos (c + 1); simp only [yb]; linarith
  have hab : ya ≤ yb := by
    have := exp_le_exp.mpr (by linarith : c - 1 ≤ c + 1); simp only [ya, yb]; linarith
  have h1 : F L s ya - H M s ya < 0 := by
    have := psi_le_log hya
    rw [log_exp] at this
    simp only [F, H]; linarith
  have h2 : 0 < F L s yb - H M s yb := by
    have := log_sub_one_le_psi hyb
    rw [show yb - 1 = exp (c + 1) by simp only [yb]; ring, log_exp] at this
    simp only [F, H]; linarith
  obtain ⟨y, hy, hy0⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hab
    (fun y hy => (hasDerivAt_D (L := L) (M := M) (s := s)
      (by linarith [hy.1] : 0 < y)).hasDerivWithinAt) h1 h2
  exact ⟨y, by linarith [hy.1], by linarith⟩

/-- Below the MLE shape, both scores are strictly positive on an interval of trial points. -/
theorem witness_pos (hmax : IsMax L M α β) {s : ℝ} (hs : 0 < s) (hsa : s < α) :
    StrictWitness L M s 1 := by
  obtain ⟨y, hy, heq⟩ := equalizer (L := L) (M := M) s
  set S := F L s y
  have hS : 0 < S := by
    by_contra! hle
    rcases hle.lt_or_eq with hlt | h0
    · have := alpha_lt hmax hs hy hlt (by rw [← heq]; exact hlt)
      linarith
    · have hm : IsMax L M s y := (isMax_iff L M).mpr ⟨hs, hy, h0, by rw [← heq]; exact h0⟩
      have := (isMax_unique L M hmax hm).1
      linarith
  -- a point below `y` where `F` is still positive
  obtain ⟨y₁, hy₁0, hy₁, hF₁⟩ : ∃ y₁, 0 < y₁ ∧ y₁ < y ∧ 0 < F L s y₁ := by
    by_cases h : 0 < F L s (y / 2)
    · exact ⟨y / 2, by positivity, by linarith, h⟩
    · obtain ⟨z, hz, hFz⟩ := F_ivt hs (by positivity : 0 < y / 2) (by linarith)
        (by linarith : F L s (y / 2) < S / 2) (by linarith : S / 2 < F L s y)
      exact ⟨z, by linarith [hz.1], hz.2, by linarith⟩
  -- a point above `y` where `H` is still positive
  obtain ⟨y₂, hy₂, hH₂⟩ : ∃ y₂, y < y₂ ∧ 0 < H M s y₂ := by
    by_cases h : 0 < H M s (2 * y)
    · exact ⟨2 * y, by linarith, h⟩
    · obtain ⟨z, hz, hHz⟩ := H_ivt hs hy (by linarith)
        (by rw [← heq]; linarith : S / 2 < H M s y) (by linarith : H M s (2 * y) < S / 2)
      exact ⟨z, hz.1, by linarith⟩
  refine ⟨y₁, y₂, hy₁0, by linarith, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith [hz.1]
  have hF : F L s y₁ ≤ F L s z := by
    rcases hz.1.lt_or_eq with h | h
    · exact (F_mono_b L hs hy₁0 h).le
    · rw [h]
  have hH : H M s y₂ ≤ H M s z := H_anti_b M hs hz0 hz.2
  constructor <;> linarith

/-- Above the MLE shape, both scores are strictly negative on an interval of trial points. -/
theorem witness_neg (hmax : IsMax L M α β) {s : ℝ} (hs : 0 < s) (hsa : α < s) :
    StrictWitness L M s (-1) := by
  obtain ⟨y, hy, heq⟩ := equalizer (L := L) (M := M) s
  set S := F L s y
  have hS : S < 0 := by
    by_contra! hle
    rcases hle.lt_or_eq with hlt | h0
    · have := alpha_gt hmax hs hy hlt (by rw [← heq]; exact hlt)
      linarith
    · have hm : IsMax L M s y := (isMax_iff L M).mpr ⟨hs, hy, h0.symm, by rw [← heq]; exact h0.symm⟩
      have := (isMax_unique L M hmax hm).1
      linarith
  -- a point below `y` where `H` is still negative
  obtain ⟨y₁, hy₁0, hy₁, hH₁⟩ : ∃ y₁, 0 < y₁ ∧ y₁ < y ∧ H M s y₁ < 0 := by
    by_cases h : H M s (y / 2) < 0
    · exact ⟨y / 2, by positivity, by linarith, h⟩
    · obtain ⟨z, hz, hHz⟩ := H_ivt hs (by positivity : 0 < y / 2) (by linarith)
        (by linarith : S / 2 < H M s (y / 2)) (by rw [← heq]; linarith : H M s y < S / 2)
      exact ⟨z, by linarith [hz.1], hz.2, by linarith⟩
  -- a point above `y` where `F` is still negative
  obtain ⟨y₂, hy₂, hF₂⟩ : ∃ y₂, y < y₂ ∧ F L s y₂ < 0 := by
    by_cases h : F L s (2 * y) < 0
    · exact ⟨2 * y, by linarith, h⟩
    · obtain ⟨z, hz, hFz⟩ := F_ivt hs hy (by linarith)
        (by linarith : F L s y < S / 2) (by linarith : S / 2 < F L s (2 * y))
      exact ⟨z, hz.1, by linarith⟩
  refine ⟨y₁, y₂, hy₁0, by linarith, fun z hz => ?_⟩
  have hz0 : 0 < z := by linarith [hz.1]
  have hF : F L s z ≤ F L s y₂ := by
    rcases hz.2.lt_or_eq with h | h
    · exact (F_mono_b L hs hz0 h).le
    · rw [h]
  have hH : H M s z ≤ H M s y₁ := H_anti_b M hs hy₁0 hz.1
  constructor <;> linarith

/-- Swapping the sample with its reflection swaps the shapes. -/
theorem isMax_swap (hmax : IsMax L M α β) : IsMax M L β α := by
  refine ⟨hmax.2.1, hmax.1, fun a' b' ha' hb' => ?_⟩
  have h := hmax.2.2 b' a' hb' ha'
  have e : ∀ a b, ell M L a b = ell L M b a := fun a b => by
    simp only [ell, logB, add_comm a b]; ring
  rw [e, e]; exact h

/-! ### Beta: the idealized pair oracle -/

/-- The idealized Beta oracle of pass `p` at shape `s`. It tries the trial points `T p` and
answers `+` when enclosures put both scores above zero at one of them, `-` when they put both
below zero at one of them. -/
noncomputable def pairSign (T : ℕ → Set ℝ) (lu hu lv hv : ℕ → ℝ → ℝ → ℝ) (p : ℕ) (s : ℝ) :
    ℤ := by
  classical exact
    if ∃ y ∈ T p, 0 < lu p s y ∧ 0 < lv p s y then 1
    else if ∃ y ∈ T p, hu p s y < 0 ∧ hv p s y < 0 then -1 else 0

/-- M12 for a search whose oracle needs a trial point with two strict score signs. The
signs are sound (`hgt`, `hlt`), every shape other than the estimate has an interval of trial
points with strict common signs (`hwit`), the trial sets eventually reach every interval
(`hdense`) and the enclosures converge. -/
theorem pair_terminates (f : Format) {x : ℝ} (hx : 0 < x) {u v : ℝ → ℝ → ℝ}
    {T : ℕ → Set ℝ} (hT : ∀ p, T p ⊆ Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Icc y₁ y₂, ∀ᶠ p in atTop, y ∈ T p)
    {lu hu lv hv : ℕ → ℝ → ℝ → ℝ}
    (hencu : ∀ p s y, lu p s y ≤ u s y ∧ u s y ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ v s y ∧ v s y ≤ hv p s y)
    (hconvu : ∀ s y, Tendsto (fun p => hu p s y - lu p s y) atTop (𝓝 0))
    (hconvv : ∀ s y, Tendsto (fun p => hv p s y - lv p s y) atTop (𝓝 0))
    (hgt : ∀ s y, 0 < s → 0 < y → 0 < u s y → 0 < v s y → s < x)
    (hlt : ∀ s y, 0 < s → 0 < y → u s y < 0 → v s y < 0 → x < s)
    (hwit : ∀ s, 0 < s → s ≠ x → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ y₁ y₂, 0 < y₁ ∧ y₁ < y₂ ∧ ∀ y ∈ Icc y₁ y₂, 0 < σ * u s y ∧ 0 < σ * v s y)
    (hnotie : ∀ k < f.inf, f.mid k ≠ x) :
    let sign := fun p k (m : Bool) => if m then pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ q < p, f.locate false (sign q) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE x k := by
  intro sign
  refine f.strict_terminates hx (fun p k m => ⟨fun hs => ?_, fun hs => ?_⟩)
    (fun k _ hk => ?_) hnotie
  · cases m
    · simp [sign] at hs
    · simp only [sign, ite_true, pairSign] at hs
      split_ifs at hs with h1 h2
      · obtain ⟨y, hy, hu0, hv0⟩ := h1
        simp only [point, ite_true]
        exact hgt _ y (f.mid_pos k) (hT p hy) (by linarith [(hencu p (f.mid k) y).1])
          (by linarith [(hencv p (f.mid k) y).1])
      all_goals simp at hs
  · cases m
    · simp [sign] at hs
    · simp only [sign, ite_true, pairSign] at hs
      split_ifs at hs with h1 h2
      · simp at hs
      · obtain ⟨y, hy, hu0, hv0⟩ := h2
        simp only [point, ite_true]
        exact hlt _ y (f.mid_pos k) (hT p hy) (by linarith [(hencu p (f.mid k) y).2])
          (by linarith [(hencv p (f.mid k) y).2])
      · simp at hs
  · set s := f.mid k
    obtain ⟨σ, hσ, y₁, y₂, hy₁, hy₁₂, hw⟩ := hwit s (f.mid_pos k) hk
    obtain ⟨y, hy, hev⟩ := hdense y₁ y₂ hy₁ hy₁₂
    obtain ⟨hu0, hv0⟩ := hw y hy
    rcases hσ with rfl | rfl
    · rw [one_mul] at hu0 hv0
      filter_upwards [hev, (hconvu s y).eventually (gt_mem_nhds hu0),
        (hconvv s y).eventually (gt_mem_nhds hv0)] with p hp h1 h2
      have : ∃ y ∈ T p, 0 < lu p s y ∧ 0 < lv p s y :=
        ⟨y, hp, by linarith [(hencu p s y).2], by linarith [(hencv p s y).2]⟩
      simp only [sign, ite_true, pairSign]
      split_ifs <;> simp
    · rw [neg_one_mul, neg_pos] at hu0 hv0
      filter_upwards [hev, (hconvu s y).eventually (gt_mem_nhds (neg_pos.mpr hu0)),
        (hconvv s y).eventually (gt_mem_nhds (neg_pos.mpr hv0))] with p hp h1 h2
      have : ∃ y ∈ T p, hu p s y < 0 ∧ hv p s y < 0 :=
        ⟨y, hp, by linarith [(hencu p s y).1], by linarith [(hencv p s y).1]⟩
      simp only [sign, ite_true, pairSign]
      split_ifs <;> simp_all

/-- Both strict witnesses at every non-tie shape, in the form `pair_terminates` takes. -/
theorem witness (hmax : IsMax L M α β) (s : ℝ) (hs : 0 < s) (hne : s ≠ α) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ y₁ y₂, 0 < y₁ ∧ y₁ < y₂ ∧ ∀ y ∈ Icc y₁ y₂, 0 < σ * F L s y ∧ 0 < σ * H M s y := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨1, Or.inl rfl, witness_pos hmax hs h⟩
  · exact ⟨-1, Or.inr rfl, witness_neg hmax hs h⟩

variable (f : Format) {T : ℕ → Set ℝ} {lu hu lv hv : ℕ → ℝ → ℝ → ℝ}

/-- M12 for the first Beta shape: the search over `a`, with trial points `b`, terminates with
the round-to-nearest-even word of `α` when no midpoint is `α`. -/
theorem beta_alpha (hmax : IsMax L M α β) (hT : ∀ p, T p ⊆ Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Icc y₁ y₂, ∀ᶠ p in atTop, y ∈ T p)
    (hencu : ∀ p s y, lu p s y ≤ F L s y ∧ F L s y ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ H M s y ∧ H M s y ≤ hv p s y)
    (hconvu : ∀ s y, Tendsto (fun p => hu p s y - lu p s y) atTop (𝓝 0))
    (hconvv : ∀ s y, Tendsto (fun p => hv p s y - lv p s y) atTop (𝓝 0))
    (hnotie : ∀ k < f.inf, f.mid k ≠ α) :
    let sign := fun p k (m : Bool) => if m then pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ q < p, f.locate false (sign q) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE α k :=
  pair_terminates f hmax.1 hT hdense hencu hencv hconvu hconvv
    (fun _ _ hs hy hu hv => alpha_gt hmax hs hy hu hv)
    (fun _ _ hs hy hu hv => alpha_lt hmax hs hy hu hv) (witness hmax) hnotie

/-- M12 for the second Beta shape: the search over `b`, with trial points `a`. -/
theorem beta_beta (hmax : IsMax L M α β) (hT : ∀ p, T p ⊆ Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Icc y₁ y₂, ∀ᶠ p in atTop, y ∈ T p)
    (hencu : ∀ p s y, lu p s y ≤ F L y s ∧ F L y s ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ H M y s ∧ H M y s ≤ hv p s y)
    (hconvu : ∀ s y, Tendsto (fun p => hu p s y - lu p s y) atTop (𝓝 0))
    (hconvv : ∀ s y, Tendsto (fun p => hv p s y - lv p s y) atTop (𝓝 0))
    (hnotie : ∀ k < f.inf, f.mid k ≠ β) :
    let sign := fun p k (m : Bool) => if m then pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ q < p, f.locate false (sign q) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE β k := by
  have hw : ∀ s, 0 < s → s ≠ β → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ y₁ y₂, 0 < y₁ ∧ y₁ < y₂ ∧ ∀ y ∈ Icc y₁ y₂, 0 < σ * F L y s ∧ 0 < σ * H M y s := by
    intro s hs hne
    obtain ⟨σ, hσ, y₁, y₂, h1, h2, hw⟩ := witness (isMax_swap hmax) s hs hne
    refine ⟨σ, hσ, y₁, y₂, h1, h2, fun y hy => ?_⟩
    obtain ⟨a, b⟩ := hw y hy
    have e1 : F L y s = H L s y := by simp only [F, H, add_comm y s]
    have e2 : H M y s = F M s y := by simp only [F, H, add_comm y s]
    exact ⟨e1 ▸ b, e2 ▸ a⟩
  exact pair_terminates f hmax.2.1 hT hdense hencu hencv hconvu hconvv
    (fun _ _ hs hy hu hv => beta_gt hmax hy hs hu hv)
    (fun _ _ hs hy hu hv => beta_lt hmax hy hs hu hv) hw hnotie

/-! ### Finite trial sets suffice -/

/-- The dyadic grid of pass `p`: `j / 2^p` for `0 < j ≤ 4^p`. -/
def grid (p : ℕ) : Set ℝ := {y | ∃ j : ℕ, 0 < j ∧ j ≤ 4 ^ p ∧ y = j / 2 ^ p}

theorem grid_finite (p : ℕ) : (grid p).Finite := by
  refine ((Finset.range (4 ^ p + 1)).finite_toSet.image (fun j : ℕ => (j : ℝ) / 2 ^ p)).subset ?_
  rintro y ⟨j, -, hj, rfl⟩
  exact ⟨j, by simp; omega, rfl⟩

theorem grid_pos (p : ℕ) : grid p ⊆ Ioi 0 := by
  rintro y ⟨j, hj, -, rfl⟩
  exact div_pos (by exact_mod_cast hj : (0 : ℝ) < j) (pow_pos two_pos p)

/-- The grids eventually reach every interval of positive reals. -/
theorem grid_dense (y₁ y₂ : ℝ) (h1 : 0 < y₁) (h12 : y₁ < y₂) :
    ∃ y ∈ Icc y₁ y₂, ∀ᶠ p in atTop, y ∈ grid p := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (1 / (y₂ - y₁)) y₂) (by norm_num : (1 : ℝ) < 2)
  have hP : (0 : ℝ) < 2 ^ N := by positivity
  have hNa : 1 / (y₂ - y₁) < 2 ^ N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNb : y₂ < 2 ^ N := lt_of_le_of_lt (le_max_right _ _) hN
  have hgap : 1 / 2 ^ N < y₂ - y₁ := by
    rw [div_lt_iff₀ hP]; rw [div_lt_iff₀ (by linarith)] at hNa; linarith
  set j := ⌈y₁ * 2 ^ N⌉₊
  have hj1 : y₁ * 2 ^ N ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < y₁ * 2 ^ N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hj0 : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have hjb : (j : ℝ) ≤ 4 ^ N := by
    have : y₁ * 2 ^ N + 1 ≤ y₂ * 2 ^ N := by
      have := (div_lt_iff₀ hP).mp hgap; nlinarith
    have h4 : (4 : ℝ) ^ N = 2 ^ N * 2 ^ N := by rw [← mul_pow]; norm_num
    nlinarith
  refine ⟨j / 2 ^ N, ⟨(le_div_iff₀ hP).mpr hj1, ?_⟩, eventually_atTop.mpr ⟨N, fun p hp => ?_⟩⟩
  · rw [div_le_iff₀ hP]
    have := (div_lt_iff₀ hP).mp hgap; nlinarith
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨j * 2 ^ d, Nat.mul_pos hj0 (by positivity), ?_, ?_⟩
    · have hjb' : j ≤ 4 ^ N := by exact_mod_cast hjb
      calc j * 2 ^ d ≤ 4 ^ N * 4 ^ d :=
            Nat.mul_le_mul hjb' (Nat.pow_le_pow_left (by norm_num) d)
        _ = 4 ^ (N + d) := (pow_add 4 N d).symm
    · push_cast
      rw [pow_add]; field_simp

/-! ### Beta under hypothesis B -/

/-- Midpoint `k` as a rational. -/
def midQ (f : Format) (k : ℕ) : ℚ := ((f.g k + f.g (k + 1) : ℕ) : ℚ) / 2 * 2 ^ (f.emin - f.p + 1)

theorem midQ_cast (f : Format) (k : ℕ) : ((midQ f k : ℚ) : ℝ) = f.mid k := by
  simp only [midQ, Format.mid, Format.val, Format.u]; push_cast; ring

/-- The midpoints of a format, as rationals: the set hypothesis B is taken over. -/
def midSet (f : Format) : Set ℚ := Set.range (midQ f)

section
variable {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (h0 : ∀ i, 0 < (q i : ℝ))
  (h1 : ∀ i, (q i : ℝ) < 1) (hd : ∀ i, ∃ N : ℕ, ∃ e : ℤ, (q i : ℝ) = N * 2 ^ e)
include hn h0 h1 hd

/-- No midpoint is a Beta shape of a dyadic sample, under hypothesis B over the midpoints
(claim M11). -/
theorem no_mid (f : Format) (hM7 : Ties.DigammaLemma) (hB : Ties.HypB (midSet f)) {a b : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) a b) : ∀ k, f.mid k ≠ a ∧ f.mid k ≠ b := by
  intro k
  obtain ⟨ha, hb⟩ := Ties.beta_no_tie hn q h0 h1 hM7 hB hd hmle (midQ f k) ⟨k, rfl⟩
  rw [midQ_cast] at ha hb
  exact ⟨Ne.symm ha, Ne.symm hb⟩

variable (f : Format) {T : ℕ → Set ℝ} {lu hu lv hv : ℕ → ℝ → ℝ → ℝ}

/-- M12 for the first Beta shape of a dyadic sample, conditional on hypothesis B. -/
theorem beta_alpha_B (hM7 : Ties.DigammaLemma) (hB : Ties.HypB (midSet f)) {α β : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) α β) (hT : ∀ p, T p ⊆ Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Icc y₁ y₂, ∀ᶠ p in atTop, y ∈ T p)
    (hencu : ∀ p s y, lu p s y ≤ F (meanL fun i => (q i : ℝ)) s y ∧
      F (meanL fun i => (q i : ℝ)) s y ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ H (meanM fun i => (q i : ℝ)) s y ∧
      H (meanM fun i => (q i : ℝ)) s y ≤ hv p s y)
    (hconvu : ∀ s y, Tendsto (fun p => hu p s y - lu p s y) atTop (𝓝 0))
    (hconvv : ∀ s y, Tendsto (fun p => hv p s y - lv p s y) atTop (𝓝 0)) :
    let sign := fun p k (m : Bool) => if m then pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ q < p, f.locate false (sign q) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE α k :=
  beta_alpha f ((isMLE_iff_isMax hn).mp hmle) hT hdense hencu hencv hconvu hconvv
    fun k _ => (no_mid hn q h0 h1 hd f hM7 hB hmle k).1

/-- M12 for the second Beta shape of a dyadic sample, conditional on hypothesis B. -/
theorem beta_beta_B (hM7 : Ties.DigammaLemma) (hB : Ties.HypB (midSet f)) {α β : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) α β) (hT : ∀ p, T p ⊆ Ioi 0)
    (hdense : ∀ y₁ y₂, 0 < y₁ → y₁ < y₂ → ∃ y ∈ Icc y₁ y₂, ∀ᶠ p in atTop, y ∈ T p)
    (hencu : ∀ p s y, lu p s y ≤ F (meanL fun i => (q i : ℝ)) y s ∧
      F (meanL fun i => (q i : ℝ)) y s ≤ hu p s y)
    (hencv : ∀ p s y, lv p s y ≤ H (meanM fun i => (q i : ℝ)) y s ∧
      H (meanM fun i => (q i : ℝ)) y s ≤ hv p s y)
    (hconvu : ∀ s y, Tendsto (fun p => hu p s y - lu p s y) atTop (𝓝 0))
    (hconvv : ∀ s y, Tendsto (fun p => hv p s y - lv p s y) atTop (𝓝 0)) :
    let sign := fun p k (m : Bool) => if m then pairSign T lu hu lv hv p (f.mid k) else 0
    ∃ p k, (∀ q < p, f.locate false (sign q) 0 f.inf = none) ∧
      f.locate false (sign p) 0 f.inf = some (k, true) ∧ f.IsRNE β k :=
  beta_beta f ((isMLE_iff_isMax hn).mp hmle) hT hdense hencu hencv hconvu hconvv
    fun k _ => (no_mid hn q h0 h1 hd f hM7 hB hmle k).2

end

end Beta

end CrMle.Strict
