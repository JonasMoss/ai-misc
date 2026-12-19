import Mathlib

/-!
# Digamma on (0, ∞) and the Gamma shape residual G = log − ψ

Mathlib has Γ, its derivative on (0, ∞), the log-convexity of Γ and a complex
digamma with no analytic properties. Here `psi` is the derivative of `log ∘ Γ`
on (0, ∞), and everything about `G x = log x - psi x` that the Gamma model
needs is proved from two facts: the recurrence `psi (x + 1) = psi x + 1 / x`,
and the log-convexity of Γ, which puts `psi x` between neighbouring secant
slopes of `log ∘ Γ`.

* `G_strictAntiOn`: G is strictly decreasing on (0, ∞). The proof sums the
  recurrence into the series `G x = ∑ g (x + m)` with
  `g y = 1/y - log (1 + 1/y)`, each term strictly decreasing.
* `G_pos`, `G_le`: `0 < G x`, and `G x ≤ 1 / (x - 1)` for `x > 1`.
* `exists_G_eq`: every `d > 0` is `G a` for some `a > 0` (by Darboux's theorem,
  so no continuity of ψ is needed); `G_injOn` makes it unique.
-/

open Real Set Filter Topology

namespace CrMle

/-- Digamma on (0, ∞): the derivative of `log ∘ Γ`. -/
noncomputable def psi (x : ℝ) : ℝ := deriv (fun y => log (Gamma y)) x

/-- The Gamma shape residual: the MLE shape solves `G a = log mean - mean log`. -/
noncomputable def G (x : ℝ) : ℝ := log x - psi x

/-- One step of the series for `G`: `G x - G (x + 1)`. -/
noncomputable def gstep (y : ℝ) : ℝ := 1 / y - log (1 + 1 / y)

theorem Gamma_differentiableAt {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Gamma x :=
  Real.differentiableAt_Gamma fun m h => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith

theorem logGamma_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => log (Gamma y)) (psi x) x :=
  ((Gamma_differentiableAt hx).log (Gamma_pos_of_pos hx).ne').hasDerivAt

theorem logGamma_add_one {x : ℝ} (hx : 0 < x) :
    log (Gamma (x + 1)) = log x + log (Gamma x) := by
  rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Gamma_pos_of_pos hx).ne']

/-- The recurrence of digamma. -/
theorem psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  have h1 : HasDerivAt (fun y => log (Gamma (y + 1))) (psi (x + 1)) x :=
    (logGamma_hasDerivAt (by linarith : 0 < x + 1)).comp_add_const x 1
  have h2 : HasDerivAt (fun y => log y + log (Gamma y)) (x⁻¹ + psi x) x :=
    (hasDerivAt_log hx.ne').add (logGamma_hasDerivAt hx)
  have heq : (fun y => log (Gamma (y + 1))) =ᶠ[𝓝 x] (fun y => log y + log (Gamma y)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact logGamma_add_one hy
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [this, one_div]; ring

/-- Log-convexity of Γ, right secant: `psi x ≤ log x`. -/
theorem psi_le_log {x : ℝ} (hx : 0 < x) : psi x ≤ log x := by
  have h := convexOn_log_Gamma.deriv_le_slope (mem_Ioi.mpr hx) (mem_Ioi.mpr (by linarith : (0 : ℝ) < x + 1))
    (by linarith : x < x + 1) (Gamma_differentiableAt hx |>.log (Gamma_pos_of_pos hx).ne')
  rw [slope_def_field] at h
  simp only [Function.comp, logGamma_add_one hx, add_sub_cancel_left, div_one] at h
  have e : psi x = deriv (log ∘ Gamma) x := rfl
  rw [e]; linarith

/-- Log-convexity of Γ, left secant: `log (x - 1) ≤ psi x` for `x > 1`. -/
theorem log_sub_one_le_psi {x : ℝ} (hx : 1 < x) : log (x - 1) ≤ psi x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have h := convexOn_log_Gamma.slope_le_deriv (mem_Ioi.mpr hx1) (mem_Ioi.mpr hx0)
    (by linarith : x - 1 < x) (Gamma_differentiableAt hx0 |>.log (Gamma_pos_of_pos hx0).ne')
  rw [slope_def_field] at h
  have e : log (Gamma x) = log (x - 1) + log (Gamma (x - 1)) := by
    have := logGamma_add_one hx1; rwa [sub_add_cancel] at this
  simp only [Function.comp, e, add_sub_cancel_right, sub_sub_cancel, div_one] at h
  exact h

theorem G_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ G x := by
  unfold G; linarith [psi_le_log hx]

theorem G_le {x : ℝ} (hx : 1 < x) : G x ≤ (x - 1)⁻¹ := by
  have hx1 : 0 < x - 1 := by linarith
  have h1 := log_sub_one_le_psi hx
  have h2 : log x - log (x - 1) ≤ (x - 1)⁻¹ := by
    rw [← Real.log_div (by linarith) hx1.ne']
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < x) hx1)
    have e : x / (x - 1) - 1 = (x - 1)⁻¹ := by field_simp; ring
    linarith
  unfold G; linarith

theorem G_sub_G_add_one {x : ℝ} (hx : 0 < x) : G x - G (x + 1) = gstep x := by
  unfold G gstep
  have e : 1 + 1 / x = (x + 1) / x := by field_simp
  rw [psi_add_one hx, e, Real.log_div (by linarith) hx.ne']
  ring

theorem gstep_pos {y : ℝ} (hy : 0 < y) : 0 < gstep y := by
  unfold gstep
  have ht : 0 < 1 / y := by positivity
  have := Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 1 / y) (by linarith)
  linarith

theorem gstep_strictAntiOn : StrictAntiOn gstep (Ioi 0) := by
  intro y hy z hz hyz
  simp only [mem_Ioi] at hy hz
  unfold gstep
  set t := 1 / y with ht
  set s := 1 / z with hs
  have hs0 : 0 < s := by positivity
  have hst : s < t := by rw [ht, hs]; exact one_div_lt_one_div_of_lt hy hyz
  -- log (1 + t) - log (1 + s) < t - s
  have hq : 0 < (1 + t) / (1 + s) := by positivity
  have hne : (1 + t) / (1 + s) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by linarith)]; intro h; linarith
  have h1 := Real.log_lt_sub_one_of_pos hq hne
  rw [Real.log_div (by linarith) (by linarith)] at h1
  have h2 : (1 + t) / (1 + s) - 1 ≤ t - s := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- `G` telescopes into the steps. -/
theorem G_eq_sum {x : ℝ} (hx : 0 < x) (n : ℕ) :
    G x = ∑ m ∈ Finset.range n, gstep (x + m) + G (x + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := G_sub_G_add_one (by positivity : 0 < x + n)
    push_cast
    rw [← add_assoc x]
    linarith

theorem tendsto_G_add_nat {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => G (x + n)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (x + n - 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := x - 1))
    refine this.congr fun n => ?_
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => G_nonneg (by positivity)) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  apply G_le
  have : (1 : ℝ) < n := by exact_mod_cast hn
  linarith

theorem hasSum_G {x : ℝ} (hx : 0 < x) : HasSum (fun m : ℕ => gstep (x + m)) (G x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => (gstep_pos (by positivity)).le)]
  have := (tendsto_const_nhds (x := G x)).sub (tendsto_G_add_nat hx)
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [G_eq_sum hx n]; ring

theorem G_strictAntiOn : StrictAntiOn G (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  refine hasSum_lt (f := fun m : ℕ => gstep (y + m)) (g := fun m : ℕ => gstep (x + m)) (i := 0)
    (fun m => (gstep_strictAntiOn (by simp only [mem_Ioi]; positivity)
      (by simp only [mem_Ioi]; positivity) (by linarith)).le) ?_ (hasSum_G hy) (hasSum_G hx)
  simpa using gstep_strictAntiOn (mem_Ioi.mpr hx) (mem_Ioi.mpr hy) hxy

theorem G_injOn : InjOn G (Ioi 0) := G_strictAntiOn.injOn

theorem G_pos {x : ℝ} (hx : 0 < x) : 0 < G x := by
  have := G_sub_G_add_one hx
  linarith [gstep_pos hx, G_nonneg (by linarith : 0 < x + 1)]

theorem log_lt_half {y : ℝ} (hy : 0 < y) : log y < y / 2 := by
  have h1 : log y = log 2 + log (y / 2) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; ring_nf
  have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < y / 2)
  have h3 := Real.log_two_lt_d9
  linarith

/-- `G` is unbounded near zero. -/
theorem exists_lt_G (d : ℝ) : ∃ x, 0 < x ∧ d < G x := by
  set t := 2 * |d| + 3 with ht
  have ht0 : 0 < t := by positivity
  refine ⟨1 / t, by positivity, ?_⟩
  have h1 := G_sub_G_add_one (by positivity : (0 : ℝ) < 1 / t)
  have h2 := G_nonneg (by positivity : (0 : ℝ) < 1 / t + 1)
  have h3 : gstep (1 / t) = t - log (1 + t) := by unfold gstep; rw [one_div_one_div]
  have h4 := log_lt_half (by linarith : (0 : ℝ) < 1 + t)
  have h5 := le_abs_self d
  linarith

/-- Every positive gap is attained, so the shape equation has a root. -/
theorem exists_G_eq {d : ℝ} (hd : 0 < d) : ∃ a, 0 < a ∧ G a = d := by
  obtain ⟨x1, hx1, h1⟩ := exists_lt_G d
  set x2 := 1 + 2 / d with hx2
  have hx2' : 1 < x2 := by have : 0 < 2 / d := by positivity
                           linarith
  have h2 : G x2 < d := by
    have := G_le hx2'
    have e : (x2 - 1)⁻¹ = d / 2 := by rw [hx2]; field_simp; ring
    linarith
  have h12 : x1 ≤ x2 := by
    by_contra h; rw [not_le] at h
    have := G_strictAntiOn (mem_Ioi.mpr (by linarith : (0 : ℝ) < x2)) (mem_Ioi.mpr hx1) h
    linarith
  -- Darboux for F = log Γ - x log x + x, whose derivative is -G
  have hF : ∀ y ∈ Icc x1 x2, HasDerivWithinAt (fun y => log (Gamma y) - y * log y + y)
      (-G y) (Icc x1 x2) y := by
    intro y hy
    have hy0 : 0 < y := by linarith [hy.1]
    have := ((logGamma_hasDerivAt hy0).sub (Real.hasDerivAt_mul_log hy0.ne')).add (hasDerivAt_id' y)
    convert this.hasDerivWithinAt using 1
    unfold G; ring
  obtain ⟨a, ha, hFa⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt h12 hF
    (show -G x1 < -d by linarith) (show -d < -G x2 by linarith)
  exact ⟨a, by linarith [ha.1], by linarith⟩

/-! ### Monotonicity and concavity of `psi` -/

theorem psi_strictMonoOn : StrictMonoOn psi (Ioi 0) := by
  intro x hx y hy hxy
  have h1 := G_strictAntiOn hx hy hxy
  have h2 := log_lt_log (mem_Ioi.mp hx) hxy
  unfold G at h1; linarith

theorem psi_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    push_cast
    rw [← add_assoc, psi_add_one (by positivity)]

theorem tendsto_psi {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => log (x + n) - ∑ k ∈ Finset.range n, 1 / (x + k)) atTop
      (𝓝 (psi x)) := by
  have := (tendsto_G_add_nat hx).add_const (psi x)
  rw [zero_add] at this
  refine this.congr fun n => ?_
  unfold G; rw [psi_add_nat hx]; ring

/-- `psi (a + b) - psi a` is antitone in `a` (concavity of `psi`), by passing the
same inequality for `log (x + n) - ∑ 1 / (x + k)` to the limit. -/
theorem psi_incr_anti {a a' b : ℝ} (ha : 0 < a) (haa : a ≤ a') (hb : 0 ≤ b) :
    psi (a' + b) - psi a' ≤ psi (a + b) - psi a := by
  have ha' : 0 < a' := by linarith
  refine le_of_tendsto_of_tendsto' ((tendsto_psi (by positivity : 0 < a' + b)).sub
    (tendsto_psi ha')) ((tendsto_psi (by positivity : 0 < a + b)).sub (tendsto_psi ha))
    fun n => ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hlog : log (a' + b + n) - log (a' + n) ≤ log (a + b + n) - log (a + n) := by
    rw [← log_div (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : ∑ k ∈ Finset.range n, (1 / (a' + k) - 1 / (a' + b + k)) ≤
      ∑ k ∈ Finset.range n, (1 / (a + k) - 1 / (a + b + k)) := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have e : ∀ c : ℝ, 0 < c → 1 / (c + k) - 1 / (c + b + k) = b / ((c + k) * (c + b + k)) :=
      fun c hc => by field_simp; ring
    rw [e a' ha', e a ha]
    gcongr
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  linarith

theorem psi_incr_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / a - 1 / (a + b) ≤ psi (a + b) - psi a := by
  have h1 := psi_add_one ha
  have h2 := psi_add_one (add_pos ha hb)
  have h3 : psi (a + 1) ≤ psi (a + b + 1) :=
    psi_strictMonoOn.monotoneOn (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity))
      (by linarith)
  linarith

end CrMle
