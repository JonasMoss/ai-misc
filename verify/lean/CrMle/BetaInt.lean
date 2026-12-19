import Mathlib

/-!
# The Beta integral and log-convexity of the Beta function

* `kern a b t = t^(a-1) (1-t)^(b-1)`, written through `exp` and `log` so that it is
  defined and positive everywhere (`kern_eq` on `(0, 1)`), and `B a b` its integral
  over `(0, 1)`.
* `Gamma_mul_Gamma`: `Γ(a) Γ(b) = Γ(a+b) B(a, b)` for `a, b > 0`, from Mathlib's
  complex Beta integral.
* `B_mid_sq_lt`: strict midpoint log-convexity, `B(mid)^2 < B(p) B(q)` for distinct
  positive pairs `p`, `q`. This is Cauchy–Schwarz with its equality case, written out:
  `∫ (λ f - g)^2 > 0` because `g / f = t^α (1-t)^β` is not constant on `(0, 1)` unless
  `α = β = 0`.
-/

open Real Set MeasureTheory intervalIntegral Filter Topology

namespace CrMle.Beta

/-- The Beta kernel `t^(a-1) (1-t)^(b-1)`, defined everywhere through `exp ∘ log`. -/
noncomputable def kern (a b t : ℝ) : ℝ := exp ((a - 1) * log t + (b - 1) * log (1 - t))

/-- The Beta function as the integral of the kernel over `(0, 1)`. -/
noncomputable def B (a b : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, kern a b t

theorem kern_pos (a b t : ℝ) : 0 < kern a b t := exp_pos _

theorem kern_mul (a b a' b' t : ℝ) :
    kern a b t * kern a' b' t = kern (a + a' - 1) (b + b' - 1) t := by
  unfold kern; rw [← exp_add]; ring_nf

theorem kern_eq {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    kern a b t = t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [kern, exp_add, rpow_def_of_pos ht.1, rpow_def_of_pos (by linarith [ht.2])]
  ring_nf

theorem uIoo_zero_one : uIoo (0 : ℝ) 1 = Ioo 0 1 := by simp [uIoo]

theorem cpx_eq {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) = ((kern a b t : ℝ) : ℂ) := by
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
  rw [kern_eq ht, Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow h1]
  push_cast; ring_nf

theorem kern_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (kern a b) volume 0 1 := by
  have h := (Complex.betaIntegral_convergent (u := a) (v := b) (by simpa using ha)
    (by simpa using hb)).norm
  refine h.congr_uIoo fun t ht => ?_
  rw [uIoo_zero_one] at ht
  simp only
  rw [cpx_eq ht, Complex.norm_of_nonneg (kern_pos a b t).le]

theorem Gamma_mul_Gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Gamma a * Gamma b = Gamma (a + b) * B a b := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := a) (t := b) (by simpa using ha)
    (by simpa using hb)
  have hB : Complex.betaIntegral a b = (B a b : ℂ) := by
    rw [Complex.betaIntegral, B, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
    rw [uIoo_zero_one] at ht
    exact cpx_eq ht
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  exact_mod_cast h

theorem B_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < B a b :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (kern_integrable ha hb)
    (fun t _ => kern_pos a b t) one_pos

theorem log_B {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    log (B a b) = log (Gamma a) + log (Gamma b) - log (Gamma (a + b)) := by
  have h := Gamma_mul_Gamma ha hb
  have g1 := Gamma_pos_of_pos ha
  have g2 := Gamma_pos_of_pos hb
  have g3 := Gamma_pos_of_pos (add_pos ha hb)
  have : B a b = Gamma a * Gamma b / Gamma (a + b) := by
    field_simp; linarith
  rw [this, log_div (by positivity) g3.ne', log_mul g1.ne' g2.ne']

theorem kern_continuousAt (a b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (kern a b) t := by
  have h0 : t ≠ 0 := ht.1.ne'
  have h1 : 1 - t ≠ 0 := by linarith [ht.2]
  unfold kern
  fun_prop (disch := assumption)

/-- If `α log t + β log (1 - t)` is constant on `(0, 1)` then `α = β = 0`. -/
theorem coeffs_zero {α β c : ℝ} (h : ∀ t ∈ Ioo (0 : ℝ) 1, α * log t + β * log (1 - t) = c) :
    α = 0 ∧ β = 0 := by
  have e1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have e2 := h (1 / 4) ⟨by norm_num, by norm_num⟩
  have e3 := h (3 / 4) ⟨by norm_num, by norm_num⟩
  norm_num at e1 e2 e3
  have hq : log (1 / 4 : ℝ) = 2 * log (1 / 2) := by
    rw [← log_rpow (by norm_num)]; norm_num
  have hC : log (3 / 4 : ℝ) < 0 := log_neg (by norm_num) (by norm_num)
  have hlt : log (1 / 4 : ℝ) < log (3 / 4) := log_lt_log (by norm_num) (by norm_num)
  norm_num at hq hC hlt
  rw [hq] at e2 e3 hlt
  have hab : α = β := by
    have : (α - β) * (2 * log 2⁻¹ - log (3 / 4)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  subst hab
  have : α * log (3 / 4) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨h, h⟩
  · linarith

/-- Strict midpoint log-convexity of `B`. -/
theorem B_mid_sq_lt {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hne : (a, b) ≠ (a', b')) :
    B ((a + a') / 2) ((b + b') / 2) ^ 2 < B a b * B a' b' := by
  set Bp := B a b
  set Bq := B a' b'
  set Bm := B ((a + a') / 2) ((b + b') / 2)
  have hBp : 0 < Bp := B_pos ha hb
  have hBm : 0 < Bm := B_pos (by positivity) (by positivity)
  set lam := Bm / Bp
  have hlam : 0 < lam := by positivity
  -- `f = kern ((a+1)/2) ((b+1)/2)`, `g` likewise; `f^2`, `f g`, `g^2` are kernels.
  set f := kern ((a + 1) / 2) ((b + 1) / 2)
  set g := kern ((a' + 1) / 2) ((b' + 1) / 2)
  have hff : ∀ t, f t * f t = kern a b t := fun t => by
    rw [kern_mul]; ring_nf
  have hfg : ∀ t, f t * g t = kern ((a + a') / 2) ((b + b') / 2) t := fun t => by
    rw [kern_mul]; ring_nf
  have hgg : ∀ t, g t * g t = kern a' b' t := fun t => by
    rw [kern_mul]; ring_nf
  set Q : ℝ → ℝ := fun t => lam ^ 2 * kern a b t - 2 * lam * kern ((a + a') / 2) ((b + b') / 2) t
    + kern a' b' t
  have hQ : ∀ t, Q t = (lam * f t - g t) ^ 2 := fun t => by
    simp only [Q, ← hff, ← hfg, ← hgg]; ring
  have iP := kern_integrable ha hb
  have iM := kern_integrable (a := (a + a') / 2) (b := (b + b') / 2) (by positivity)
    (by positivity)
  have iQ' := kern_integrable ha' hb'
  have iQ : IntervalIntegrable Q volume 0 1 :=
    ((iP.const_mul _).sub (iM.const_mul _)).add iQ'
  have hint : ∫ t in (0 : ℝ)..1, Q t = lam ^ 2 * Bp - 2 * lam * Bm + Bq := by
    simp only [Q]
    rw [intervalIntegral.integral_add ((iP.const_mul _).sub (iM.const_mul _)) iQ',
      intervalIntegral.integral_sub (iP.const_mul _) (iM.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  -- Some `t0 ∈ (0, 1)` has `lam f t0 ≠ g t0`.
  obtain ⟨t0, ht0, hne0⟩ : ∃ t0 ∈ Ioo (0 : ℝ) 1, lam * f t0 ≠ g t0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have key : ∀ t ∈ Ioo (0 : ℝ) 1,
        ((a' - a) / 2) * log t + ((b' - b) / 2) * log (1 - t) = log lam := by
      intro t ht
      have h := congrArg log (hcon t ht)
      simp only [f, g, kern] at h
      rw [log_mul hlam.ne' (exp_pos _).ne', log_exp, log_exp] at h
      linarith
    obtain ⟨h1, h2⟩ := coeffs_zero key
    apply hne
    rw [Prod.mk.injEq]
    constructor <;> linarith
  -- `Q > 0` near `t0`, so its integral is positive.
  have hQt0 : 0 < Q t0 := by
    rw [hQ]; exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.mpr hne0)).symm
  have hQc : ContinuousAt Q t0 := by
    have := kern_continuousAt a b ht0
    have := kern_continuousAt ((a + a') / 2) ((b + b') / 2) ht0
    have := kern_continuousAt a' b' ht0
    simp only [Q]; fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hQc.eventually (lt_mem_nhds hQt0))
  have hmin : 0 < min t0 (1 - t0) := lt_min ht0.1 (by linarith [ht0.2])
  set δ := min (ε / 2) (min t0 (1 - t0) / 2)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ2 : δ ≤ min t0 (1 - t0) / 2 := min_le_right _ _
  have hm1 : min t0 (1 - t0) ≤ t0 := min_le_left _ _
  have hm2 : min t0 (1 - t0) ≤ 1 - t0 := min_le_right _ _
  have hsub : 0 < ∫ t in (t0 - δ)..(t0 + δ), Q t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (iQ.mono_set ?_)
      (fun t ht => ?_) (by linarith)
    · rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
      exact Icc_subset_Icc (by linarith) (by linarith)
    · apply hball
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hle : ∫ t in (t0 - δ)..(t0 + δ), Q t ≤ ∫ t in (0 : ℝ)..1, Q t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun t => by simp only [Pi.zero_apply]; rw [hQ]; positivity) iQ
  have hpos : 0 < lam ^ 2 * Bp - 2 * lam * Bm + Bq := by linarith
  have e : lam ^ 2 * Bp - 2 * lam * Bm + Bq = Bq - Bm ^ 2 / Bp := by
    simp only [lam]; field_simp; ring
  rw [e, sub_pos, div_lt_iff₀ hBp] at hpos
  linarith

end CrMle.Beta
