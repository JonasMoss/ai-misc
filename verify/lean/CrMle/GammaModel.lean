import CrMle.Digamma
import CrMle.Locate

/-!
# The Gamma model: MLE, sign tests and rounding

Observations `x : Fin n → ℝ`, all positive, `n ≥ 1`. The Gamma density with
shape `a` and rate `b` gives the log likelihood `loglik x a b`. With
`m = mean x`, `L = meanLog x` and the gap `d = log m - L`:

* `gap_pos`, `gap_eq_zero`: `d > 0` for a nonconstant sample, `d = 0` for a
  constant one (strict Jensen for `log`).
* `isMLE_iff`: for a nonconstant sample, `(a, b)` maximizes the likelihood
  over `(0, ∞)²` iff `G a = d` and `b = a / m`. With `exists_G_eq` and
  `G_injOn`, `existsUnique_mle` gives exactly one MLE (claim M1).
* `not_isMLE_of_const`: a constant sample has no MLE.
* `shape_gt_iff`, `rate_gt_iff`, `scale_gt_iff`: the sign tests of the C code
  (claim M2), and `shape_residual` etc. their residuals, strictly decreasing
  with the estimate as root.
* `locate_shape`, `locate_rate`, `locate_scale`: with an oracle that reports
  these sign tests correctly whenever it answers, `locate` returns the
  round-to-nearest-even word of the estimate, or on the last pass a faithful
  one, in any binary format.
-/

open Real Set

namespace CrMle.GammaModel

variable {n : ℕ} (x : Fin n → ℝ)

/-- Log likelihood of the Gamma distribution with shape `a` and rate `b`. -/
noncomputable def loglik (a b : ℝ) : ℝ :=
  ∑ i, (a * log b - log (Gamma a) + (a - 1) * log (x i) - b * x i)

noncomputable def mean : ℝ := (∑ i, x i) / n
noncomputable def meanLog : ℝ := (∑ i, log (x i)) / n

/-- The log gap `log (mean) - mean (log)` that the shape equation `G a = d` uses. -/
noncomputable def gap : ℝ := log (mean x) - meanLog x

/-- `(a, b)` is a maximum likelihood estimate: positive, and no positive
parameter pair has a larger likelihood. -/
def IsMLE (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ a' b', 0 < a' → 0 < b' → loglik x a' b' ≤ loglik x a b

/-- The profile, up to the constant `-L`: `loglik x a (a / m) = n (prof d a - L)`. -/
noncomputable def prof (d a : ℝ) : ℝ := a * log a - a - log (Gamma a) - a * d

variable {x}

section
variable (hn : 0 < n) (hx : ∀ i, 0 < x i)
include hn hx

theorem mean_pos : 0 < mean x := by
  unfold mean
  have : 0 < ∑ i, x i := Finset.sum_pos (fun i _ => hx i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  positivity

omit hx in
theorem sum_eq_mean : ∑ i, x i = n * mean x := by
  unfold mean; field_simp

omit hx in
theorem sum_log_eq : ∑ i, log (x i) = n * meanLog x := by
  unfold meanLog; field_simp

omit hx in
theorem loglik_eq (a b : ℝ) :
    loglik x a b = n * (a * log b - log (Gamma a) + (a - 1) * meanLog x - b * mean x) := by
  unfold loglik
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, ← Finset.mul_sum, sum_log_eq hn, sum_eq_mean hn]
  simp only [nsmul_eq_mul]
  ring

/-- For fixed shape the rate `a / m` is the unique best. -/
theorem loglik_le_profile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    loglik x a b ≤ n * (prof (gap x) a - meanLog x) ∧
      (loglik x a b = n * (prof (gap x) a - meanLog x) → b = a / mean x) := by
  have hm := mean_pos hn hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : loglik x a b - n * (prof (gap x) a - meanLog x) =
      n * a * (log (b * mean x / a) - (b * mean x / a - 1)) := by
    rw [loglik_eq hn, Real.log_div (by positivity) ha.ne', Real.log_mul hb.ne' hm.ne']
    unfold prof gap
    field_simp
    ring
  have hy : 0 < b * mean x / a := by positivity
  constructor
  · have := Real.log_le_sub_one_of_pos hy
    have : n * a * (log (b * mean x / a) - (b * mean x / a - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    linarith
  · intro heq
    by_contra hne
    have h1 : b * mean x / a ≠ 1 := by
      intro h; apply hne; field_simp at h ⊢; linarith
    have := Real.log_lt_sub_one_of_pos hy h1
    have : n * a * (log (b * mean x / a) - (b * mean x / a - 1)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith

theorem loglik_profile {a : ℝ} (ha : 0 < a) :
    loglik x a (a / mean x) = n * (prof (gap x) a - meanLog x) := by
  have hm := mean_pos hn hx
  rw [loglik_eq hn, Real.log_div ha.ne' hm.ne']
  unfold prof gap
  field_simp
  ring

/-- Strict Jensen: a nonconstant sample has a positive gap. -/
theorem gap_pos (hnc : ∃ i j, x i ≠ x j) : 0 < gap x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, j, hij⟩ := hnc
  have h := strictConcaveOn_log_Ioi.lt_map_sum (t := Finset.univ) (w := fun _ => (1 : ℝ) / n)
    (p := x) (fun _ _ => by positivity) (by simp [Finset.card_univ]; field_simp)
    (fun k _ => hx k) ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij⟩
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  unfold gap mean meanLog
  have e1 : (∑ i, x i) / n = 1 / n * ∑ i, x i := by ring
  have e2 : (∑ i, log (x i)) / n = 1 / n * ∑ i, log (x i) := by ring
  rw [e1, e2]
  linarith

omit hx in
theorem gap_eq_zero (hc : ∀ i j, x i = x j) : gap x = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ∑ i, x i = n * x ⟨0, hn⟩ := by
    rw [Finset.sum_congr rfl fun i _ => hc i ⟨0, hn⟩, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have h2 : ∑ i, log (x i) = n * log (x ⟨0, hn⟩) := by
    rw [Finset.sum_congr rfl fun i _ => congrArg log (hc i ⟨0, hn⟩), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold gap mean meanLog
  rw [h1, h2]
  field_simp
  ring

end

/-! ### The profile in the shape -/

theorem prof_hasDerivAt (d : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (prof d) (G a - d) a := by
  have := (((Real.hasDerivAt_mul_log ha.ne').sub (hasDerivAt_id' a)).sub
    (logGamma_hasDerivAt ha)).sub ((hasDerivAt_id' a).mul_const d)
  convert this using 1
  · funext y; simp [prof]
  · unfold G; ring

/-- The profile rises strictly up to the root of `G a = d` and falls after it. -/
theorem prof_lt {d r a : ℝ} (hr : 0 < r) (hroot : G r = d) (ha : 0 < a) (hne : a ≠ r) :
    prof d a < prof d r := by
  have hcont : ∀ s ⊆ Ioi (0 : ℝ), ContinuousOn (prof d) s := fun s hs =>
    fun y hy => (prof_hasDerivAt d (hs hy)).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne hne with h | h
  · refine strictMonoOn_of_deriv_pos (convex_Icc a r) (hcont _ fun y hy => lt_of_lt_of_le ha hy.1)
      (fun y hy => ?_) (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rw [interior_Icc] at hy
    have hy0 : 0 < y := lt_trans ha hy.1
    rw [(prof_hasDerivAt d hy0).deriv, ← hroot]
    exact sub_pos.mpr (G_strictAntiOn (Set.mem_Ioi.mpr hy0) (Set.mem_Ioi.mpr hr) hy.2)
  · refine strictAntiOn_of_deriv_neg (convex_Icc r a) (hcont _ fun y hy => lt_of_lt_of_le hr hy.1)
      (fun y hy => ?_) (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
    rw [interior_Icc] at hy
    have hy0 : 0 < y := lt_trans hr hy.1
    rw [(prof_hasDerivAt d hy0).deriv, ← hroot]
    exact sub_neg.mpr (G_strictAntiOn (Set.mem_Ioi.mpr hr) (Set.mem_Ioi.mpr hy0) hy.1)

/-! ### Maximum likelihood -/

section
variable (hn : 0 < n) (hx : ∀ i, 0 < x i)
include hn hx

/-- For a nonconstant sample, the MLEs are exactly the pairs with `G a = d`
and `b = a / m`. -/
theorem isMLE_iff (hnc : ∃ i j, x i ≠ x j) {a b : ℝ} :
    IsMLE x a b ↔ 0 < a ∧ G a = gap x ∧ b = a / mean x := by
  have hm := mean_pos hn hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨r, hr, hroot⟩ := exists_G_eq (gap_pos hn hx hnc)
  constructor
  · rintro ⟨ha, hb, hmax⟩
    have h1 := hmax r (r / mean x) hr (by positivity)
    rw [loglik_profile hn hx hr] at h1
    obtain ⟨h2, h3⟩ := loglik_le_profile hn hx ha hb
    have har : a = r := by
      by_contra hne
      have := prof_lt hr hroot ha hne
      have : n * (prof (gap x) a - meanLog x) < n * (prof (gap x) r - meanLog x) := by
        apply mul_lt_mul_of_pos_left _ hn'; linarith
      linarith
    subst har
    exact ⟨ha, hroot, h3 (le_antisymm h2 (by linarith))⟩
  · rintro ⟨ha, hG, rfl⟩
    refine ⟨ha, by positivity, fun a' b' ha' hb' => ?_⟩
    rw [loglik_profile hn hx ha]
    refine (loglik_le_profile hn hx ha' hb').1.trans ?_
    apply mul_le_mul_of_nonneg_left _ hn'.le
    rcases eq_or_ne a' a with h | h
    · rw [h]
    · linarith [prof_lt ha hG ha' h]

/-- A nonconstant sample has exactly one MLE (claim M1). -/
theorem existsUnique_mle (hnc : ∃ i j, x i ≠ x j) : ∃! p : ℝ × ℝ, IsMLE x p.1 p.2 := by
  obtain ⟨r, hr, hroot⟩ := exists_G_eq (gap_pos hn hx hnc)
  refine ⟨(r, r / mean x), (isMLE_iff hn hx hnc).mpr ⟨hr, hroot, rfl⟩, ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨ha, hG, hb⟩ := (isMLE_iff hn hx hnc).mp h
  simp only at ha hG hb
  have har : a = r := G_injOn (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hr) (hG.trans hroot.symm)
  rw [Prod.mk.injEq]
  exact ⟨har, by rw [hb, har]⟩

/-- A constant sample has no MLE: the likelihood keeps rising with the shape. -/
theorem not_isMLE_of_const (hc : ∀ i j, x i = x j) (a b : ℝ) : ¬ IsMLE x a b := by
  rintro ⟨ha, hb, hmax⟩
  have hm := mean_pos hn hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := gap_eq_zero hn hc
  have h1 := hmax (a + 1) ((a + 1) / mean x) (by linarith) (by positivity)
  rw [loglik_profile hn hx (by linarith)] at h1
  have h2 := (loglik_le_profile hn hx ha hb).1
  -- with d = 0 the profile is strictly increasing
  have hinc : prof (gap x) a < prof (gap x) (a + 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a (a + 1)) ?_ (fun y hy => ?_)
      (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    · exact fun y hy => (prof_hasDerivAt _ (lt_of_lt_of_le ha hy.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hy
      rw [(prof_hasDerivAt _ (lt_trans ha hy.1)).deriv, hd, sub_zero]
      exact G_pos (lt_trans ha hy.1)
  have : n * (prof (gap x) a - meanLog x) < n * (prof (gap x) (a + 1) - meanLog x) := by
    apply mul_lt_mul_of_pos_left _ hn'; linarith
  linarith

end

/-! ### Sign tests (claim M2)

`a` is the MLE shape, a positive root of `G a = d`; `m > 0` the mean. -/

section
variable {a d m : ℝ} (ha : 0 < a) (hroot : G a = d) (hm : 0 < m)
include ha hroot

theorem shape_gt_iff {b : ℝ} (hb : 0 < b) : b < a ↔ d < G b := by
  rw [← hroot]; exact (StrictAntiOn.lt_iff_gt G_strictAntiOn (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)).symm

include hm

theorem rate_gt_iff {b : ℝ} (hb : 0 < b) : b < a / m ↔ d < G (b * m) := by
  rw [lt_div_iff₀ hm]; exact shape_gt_iff ha hroot (by positivity)

theorem scale_gt_iff {b : ℝ} (hb : 0 < b) : b < m / a ↔ G (m / b) < d := by
  have e : b < m / a ↔ a < m / b := by rw [lt_div_iff₀ ha, lt_div_iff₀ hb, mul_comm]
  rw [e, ← hroot]
  exact (StrictAntiOn.lt_iff_gt G_strictAntiOn (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr ha)).symm

end

/-! ### Residuals and the search -/

section
variable {a d m : ℝ} (ha : 0 < a) (hroot : G a = d) (hm : 0 < m)
include ha hroot

omit ha in
theorem shape_residual :
    StrictAntiOn (fun b => G b - d) (Ioi 0) ∧ (fun b => G b - d) a = 0 :=
  ⟨fun _ hb _ hc h => by beta_reduce; linarith [G_strictAntiOn hb hc h], by simp [hroot]⟩

include hm

omit ha in
theorem rate_residual :
    StrictAntiOn (fun b => G (b * m) - d) (Ioi 0) ∧ (fun b => G (b * m) - d) (a / m) = 0 := by
  refine ⟨fun b hb c hc h => ?_, by simp [div_mul_cancel₀ a hm.ne', hroot]⟩
  simp only [Set.mem_Ioi] at hb hc
  have := G_strictAntiOn (Set.mem_Ioi.mpr (by positivity : 0 < b * m))
    (Set.mem_Ioi.mpr (by positivity : 0 < c * m)) (mul_lt_mul_of_pos_right h hm)
  beta_reduce; linarith

omit ha in
theorem scale_residual :
    StrictAntiOn (fun b => d - G (m / b)) (Ioi 0) ∧ (fun b => d - G (m / b)) (m / a) = 0 := by
  refine ⟨fun b hb c hc h => ?_, by simp [div_div_cancel₀ hm.ne', hroot]⟩
  simp only [Set.mem_Ioi] at hb hc
  have := G_strictAntiOn (Set.mem_Ioi.mpr (by positivity : 0 < m / c))
    (Set.mem_Ioi.mpr (by positivity : 0 < m / b)) (div_lt_div_of_pos_left hm hb h)
  beta_reduce; linarith

variable (f : Format) {last : Bool} {sign : ℕ → Bool → ℤ} {k : ℕ} {bit : Bool}

omit hm in
/-- The shape search: an oracle that answers `+` only when `G (point) > d`
and `-` only when `G (point) < d` drives `locate` to the round-to-nearest-even
word of the MLE shape, or on the last pass to a faithful word. -/
theorem locate_shape
    (hpos : ∀ k m', 0 < sign k m' → 0 < f.point k m' → d < G (f.point k m'))
    (hneg : ∀ k m', sign k m' < 0 → 0 < f.point k m' ∧ G (f.point k m') < d)
    (hres : f.locate last sign 0 f.inf = some (k, bit)) :
    (bit = true → f.IsRNE a k) ∧ (bit = false → f.Faithful a k) := by
  obtain ⟨hr, h0⟩ := shape_residual hroot
  refine f.locate_sound ha (f.signSound_of_residual hr ha h0 (fun k m' hs hp => ?_)
    (fun k m' hs => ?_)) hres
  · linarith [hpos k m' hs hp]
  · obtain ⟨hp, h⟩ := hneg k m' hs; exact ⟨hp, by linarith⟩

theorem locate_rate
    (hpos : ∀ k m', 0 < sign k m' → 0 < f.point k m' → d < G (f.point k m' * m))
    (hneg : ∀ k m', sign k m' < 0 → 0 < f.point k m' ∧ G (f.point k m' * m) < d)
    (hres : f.locate last sign 0 f.inf = some (k, bit)) :
    (bit = true → f.IsRNE (a / m) k) ∧ (bit = false → f.Faithful (a / m) k) := by
  obtain ⟨hr, h0⟩ := rate_residual hroot hm
  refine f.locate_sound (by positivity) (f.signSound_of_residual hr (by positivity) h0
    (fun k m' hs hp => ?_) (fun k m' hs => ?_)) hres
  · linarith [hpos k m' hs hp]
  · obtain ⟨hp, h⟩ := hneg k m' hs; exact ⟨hp, by linarith⟩

theorem locate_scale
    (hpos : ∀ k m', 0 < sign k m' → 0 < f.point k m' → G (m / f.point k m') < d)
    (hneg : ∀ k m', sign k m' < 0 → 0 < f.point k m' ∧ d < G (m / f.point k m'))
    (hres : f.locate last sign 0 f.inf = some (k, bit)) :
    (bit = true → f.IsRNE (m / a) k) ∧ (bit = false → f.Faithful (m / a) k) := by
  obtain ⟨hr, h0⟩ := scale_residual hroot hm
  refine f.locate_sound (by positivity) (f.signSound_of_residual hr (by positivity) h0
    (fun k m' hs hp => ?_) (fun k m' hs => ?_)) hres
  · linarith [hpos k m' hs hp]
  · obtain ⟨hp, h⟩ := hneg k m' hs; exact ⟨hp, by linarith⟩

end

end CrMle.GammaModel
