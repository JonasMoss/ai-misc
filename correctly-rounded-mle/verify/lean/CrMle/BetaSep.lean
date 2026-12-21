import CrMle.BetaModel
import CrMle.Fallback

/-!
# Separation of the Beta fallback

The Beta fallback tests a coordinate `x` by searching for the equalizer `y`, where the two
scores agree, and reading the sign of their common value `S`. Its last pass is faithful
because the common scores at a midpoint and at a neighbour are far apart. This file proves
that separation, for two equalizer points `p = (x, y)` and `p' = (x', y')` with midpoint `m`
and `σ = (x' - x) + (y' - y)`:

* `sep_defect`: `(S - S') σ ≥ 2 log (B(p) B(p') / B(m)²)`, from the gradient inequality of
  the concave log likelihood at `p` and `p'` toward `m`.
* `defect_eq`: with `w = √k_p`, `w' = √k_{p'}` and `c₀ = B(m)/B(p)`,
  `∫ (w' - c₀ w)² = B(p') - B(m)²/B(p)`, which is Cauchy–Schwarz made exact.
* `B_grow`: testing `w' - c₀ w` against `w h`, where `h` is the Stein operator of `Beta(x, y)`
  applied to `t - E_m t`, gives `B(p') ≥ B(m)²/B(p) · (1 + K)` with
  `K = σ² Var_m(t)² / (4 (1/4 + x + y)²)`. Only quadratic Beta moments enter, through
  `B(a + 1, b) = a/(a + b) B(a, b)`; no density or Stirling bound is needed.
* `sep_moment`: hence `(S - S') σ ≥ 2 log (1 + K)`.
* `beta_sep`: on the bracket of the binary64 Beta fallback (FORMATS.md), `x < x'` in
  `[2^-1075, 2^1024]` at least `2^-1129` apart and `y, y'` in `[2^-1077, 2^2101]`, the common
  score drops by more than `2^-22300`.
* `y_bracket`: with both mean logs in `[-745, 0]`, every equal-score `y` for `x` in
  `[2^-1075, 2^1024]` lies in `[2^-1077, 2^2101]`.
* `beta_sep_data`: hence the separation holds for any sample in `[2^-1074, 1 - 2^-1074]`,
  which contains every binary64 value in `(0, 1)`.

The floating-point error budget of the C code is not proved here.
-/

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace CrMle.BetaSep

open CrMle.Beta (kern B kern_pos kern_mul kern_integrable B_pos)
open CrMle.BetaModel

variable {L M x y x' y' : ℝ}

/-- Step 1: the gradient inequality at both equalizer points toward their midpoint. -/
theorem sep_defect (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hS : F L x y = H M x y) (hS' : F L x' y' = H M x' y') :
    2 * (log (B x y) + log (B x' y') - 2 * log (B ((x + x') / 2) ((y + y') / 2))) ≤
      (F L x y - F L x' y') * ((x' - x) + (y' - y)) := by
  have hmx : 0 < (x + x') / 2 := by linarith
  have hmy : 0 < (y + y') / 2 := by linarith
  have g1 := ell_le_grad L M hx hy hmx hmy
  have g2 := ell_le_grad L M hx' hy' hmx hmy
  rw [← hS] at g1
  rw [← hS'] at g2
  unfold ell at g1 g2
  rw [logB_eq hx hy, logB_eq hmx hmy] at g1
  rw [logB_eq hx' hy', logB_eq hmx hmy] at g2
  nlinarith

/-- The kernel with halved exponents squares to the kernel. -/
theorem half_sq (a b t : ℝ) : kern ((a + 1) / 2) ((b + 1) / 2) t ^ 2 = kern a b t := by
  rw [sq, kern_mul]; congr 1 <;> ring

theorem half_mul (a b a' b' t : ℝ) :
    kern ((a + 1) / 2) ((b + 1) / 2) t * kern ((a' + 1) / 2) ((b' + 1) / 2) t =
      kern ((a + a') / 2) ((b + b') / 2) t := by
  rw [kern_mul]; congr 1 <;> ring

/-- The integrand `(w' - c w)²`, expanded into kernels. -/
theorem sq_expand (c t : ℝ) :
    (kern ((x' + 1) / 2) ((y' + 1) / 2) t - c * kern ((x + 1) / 2) ((y + 1) / 2) t) ^ 2 =
      kern x' y' t - 2 * c * kern ((x + x') / 2) ((y + y') / 2) t + c ^ 2 * kern x y t := by
  have e : ∀ w w' : ℝ, (w' - c * w) ^ 2 = w' ^ 2 - 2 * c * (w * w') + c ^ 2 * w ^ 2 :=
    fun w w' => by ring
  rw [e, half_sq, half_sq, half_mul]

theorem integrable_sq (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') (c : ℝ) :
    IntervalIntegrable (fun t => (kern ((x' + 1) / 2) ((y' + 1) / 2) t -
      c * kern ((x + 1) / 2) ((y + 1) / 2) t) ^ 2) volume 0 1 := by
  have hm := kern_integrable (a := (x + x') / 2) (b := (y + y') / 2) (by linarith) (by linarith)
  rw [funext fun t => sq_expand c t]
  exact ((kern_integrable hx' hy').sub (hm.const_mul (2 * c))).add
    ((kern_integrable hx hy).const_mul (c ^ 2))

/-- Step 2: the Cauchy–Schwarz defect is an integral of a square. -/
theorem defect_eq (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') :
    ∫ t in (0 : ℝ)..1, (kern ((x' + 1) / 2) ((y' + 1) / 2) t -
        B ((x + x') / 2) ((y + y') / 2) / B x y * kern ((x + 1) / 2) ((y + 1) / 2) t) ^ 2 =
      B x' y' - B ((x + x') / 2) ((y + y') / 2) ^ 2 / B x y := by
  set c := B ((x + x') / 2) ((y + y') / 2) / B x y
  have hm := kern_integrable (a := (x + x') / 2) (b := (y + y') / 2) (by linarith) (by linarith)
  rw [funext fun t => sq_expand c t,
    integral_add ((kern_integrable hx' hy').sub (hm.const_mul _))
      ((kern_integrable hx hy).const_mul _),
    integral_sub (kern_integrable hx' hy') (hm.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change B x' y' - 2 * c * B ((x + x') / 2) ((y + y') / 2) + c ^ 2 * B x y = _
  have hB := B_pos hx hy
  simp only [c]
  field_simp
  ring

/-! ### Beta moments -/

theorem kern_t {a b t : ℝ} (ht : 0 < t) : kern a b t * t = kern (a + 1) b t := by
  have h : kern 2 1 t = t := by
    unfold kern
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show (1 : ℝ) - 1 = 0 by norm_num, one_mul, zero_mul,
      add_zero, exp_log ht]
  calc kern a b t * t = kern a b t * kern 2 1 t := by rw [h]
    _ = kern (a + 1) b t := by rw [kern_mul]; congr 1 <;> ring

/-- `B(a + 1, b) = a/(a + b) B(a, b)`. -/
theorem B_succ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : B (a + 1) b = a / (a + b) * B a b := by
  have hab : 0 < a + b := by linarith
  have h1 := CrMle.Beta.Gamma_mul_Gamma (by linarith : 0 < a + 1) hb
  have h0 := CrMle.Beta.Gamma_mul_Gamma ha hb
  rw [Real.Gamma_add_one ha.ne', show a + 1 + b = (a + b) + 1 by ring,
    Real.Gamma_add_one hab.ne'] at h1
  have hg := Real.Gamma_pos_of_pos hab
  have e : Gamma (a + b) * (B (a + 1) b * (a + b)) = Gamma (a + b) * (a * B a b) := by
    linear_combination -h1 + a * h0
  have e2 := mul_left_cancel₀ hg.ne' e
  field_simp
  linarith

/-- The kernel integral of a quadratic: `B(a, b)` times its mean under `Beta(a, b)`. -/
theorem int_quad {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 h1 h2 : ℝ) :
    ∫ t in (0 : ℝ)..1, kern a b t * (h0 + h1 * t + h2 * t ^ 2) =
      B a b * (h0 + h1 * (a / (a + b)) + h2 * (a * (a + 1) / ((a + b) * (a + b + 1)))) := by
  have e : ∫ t in (0 : ℝ)..1, kern a b t * (h0 + h1 * t + h2 * t ^ 2) =
      ∫ t in (0 : ℝ)..1, (h0 * kern a b t + h1 * kern (a + 1) b t + h2 * kern (a + 1 + 1) b t) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    have e1 := kern_t (a := a) (b := b) ht.1
    have e2 := kern_t (a := a + 1) (b := b) ht.1
    rw [← e2, ← e1]; ring
  have i0 := kern_integrable ha hb
  have i1 := kern_integrable (a := a + 1) (b := b) (by linarith) hb
  have i2 := kern_integrable (a := a + 1 + 1) (b := b) (by linarith) hb
  rw [e, integral_add ((i0.const_mul h0).add (i1.const_mul h1)) (i2.const_mul h2),
    integral_add (i0.const_mul h0) (i1.const_mul h1), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change h0 * B a b + h1 * B (a + 1) b + h2 * B (a + 1 + 1) b = _
  rw [B_succ (by linarith : 0 < a + 1) hb, B_succ ha hb]
  have hab : 0 < a + b := by linarith
  field_simp
  ring

/-! ### The Stein test function

For `Beta(x, y)` and `φ(t) = t - c`, the Stein operator gives
`h(t) = t(1 - t) + (x - (x + y) t)(t - c)`. Its mean is zero under `Beta(x, y)` for every `c`,
and under the midpoint `Beta(a, b)`, with `c` the mean of `t` there, it is
`((x' - x) + (y' - y))/2 · Var_{a,b}(t)`. -/

/-- The variance of `t` under `Beta(a, b)`. -/
noncomputable def var (a b : ℝ) : ℝ := a * b / ((a + b) ^ 2 * (a + b + 1))

/-- The gain: `B(p') ≥ B(m)²/B(p) · (1 + kk)`. -/
noncomputable def kk (x y x' y' : ℝ) : ℝ :=
  ((x' - x) + (y' - y)) ^ 2 * var ((x + x') / 2) ((y + y') / 2) ^ 2 / (4 * (1 / 4 + x + y) ^ 2)

theorem mean_p {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (c : ℝ) :
    -(x * c) + (1 + x + (x + y) * c) * (x / (x + y)) +
      -(1 + x + y) * (x * (x + 1) / ((x + y) * (x + y + 1))) = 0 := by
  have : 0 < x + y := by linarith
  field_simp; ring

theorem mean_m {x y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(x * (a / (a + b))) + (1 + x + (x + y) * (a / (a + b))) * (a / (a + b)) +
      -(1 + x + y) * (a * (a + 1) / ((a + b) * (a + b + 1))) =
      (2 * (a - x) + 2 * (b - y)) / 2 * var a b := by
  have : 0 < a + b := by linarith
  unfold var; field_simp; ring

theorem h_sq_le {x y c t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (-(x * c) + (1 + x + (x + y) * c) * t + -(1 + x + y) * t ^ 2) ^ 2 ≤ (1 / 4 + x + y) ^ 2 := by
  have h1 : |t * (1 - t)| ≤ 1 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (t - 1 / 2)]
  have h2 : |x - (x + y) * t| ≤ x + y := by rw [abs_le]; constructor <;> nlinarith
  have h3 : |t - c| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have h4 : |t * (1 - t) + (x - (x + y) * t) * (t - c)| ≤ 1 / 4 + x + y := by
    calc _ ≤ |t * (1 - t)| + |(x - (x + y) * t) * (t - c)| := abs_add_le _ _
      _ = |t * (1 - t)| + |x - (x + y) * t| * |t - c| := by rw [abs_mul (x - (x + y) * t)]
      _ ≤ 1 / 4 + (x + y) * 1 := by gcongr
      _ = _ := by ring
  have e : -(x * c) + (1 + x + (x + y) * c) * t + -(1 + x + y) * t ^ 2 =
      t * (1 - t) + (x - (x + y) * t) * (t - c) := by ring
  rw [e]
  exact sq_le_sq' (abs_le.mp h4).1 (abs_le.mp h4).2

theorem quad_cont (h0 h1 h2 : ℝ) : Continuous fun t : ℝ => h0 + h1 * t + h2 * t ^ 2 := by
  fun_prop

/-- Step 3: Cauchy–Schwarz against the Stein test function. -/
theorem B_grow (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y') :
    B ((x + x') / 2) ((y + y') / 2) ^ 2 / B x y * (1 + kk x y x' y') ≤ B x' y' := by
  have ha : 0 < (x + x') / 2 := by linarith
  have hb : 0 < (y + y') / 2 := by linarith
  have hBp := B_pos hx hy
  have hBm := B_pos ha hb
  have hc0 : 0 ≤ (x + x') / 2 / ((x + x') / 2 + (y + y') / 2) := by positivity
  have hc1 : (x + x') / 2 / ((x + x') / 2 + (y + y') / 2) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  set c := (x + x') / 2 / ((x + x') / 2 + (y + y') / 2) with hc
  set c₀ := B ((x + x') / 2) ((y + y') / 2) / B x y with hc₀
  set h0 := -(x * c)
  set h1 := 1 + x + (x + y) * c
  set h2 := -(1 + x + y)
  set σ := (x' - x) + (y' - y)
  set H2 := (1 / 4 + x + y) ^ 2
  have hH2 : 0 < H2 := by positivity
  set X := B ((x + x') / 2) ((y + y') / 2) * (σ / 2 * var ((x + x') / 2) ((y + y') / 2))
  set lam := X / (H2 * B x y)
  -- the moments
  have hIp : ∫ t in (0 : ℝ)..1, kern x y t * (h0 + h1 * t + h2 * t ^ 2) = 0 := by
    rw [int_quad hx hy, mean_p hx hy, mul_zero]
  have hIm : ∫ t in (0 : ℝ)..1, kern ((x + x') / 2) ((y + y') / 2) t *
      (h0 + h1 * t + h2 * t ^ 2) = X := by
    rw [int_quad ha hb, mean_m ha hb]
    congr 3; ring
  -- the pointwise inequality
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * lam * (kern ((x + x') / 2) ((y + y') / 2) t * (h0 + h1 * t + h2 * t ^ 2) -
          c₀ * (kern x y t * (h0 + h1 * t + h2 * t ^ 2))) - lam ^ 2 * H2 * kern x y t ≤
        (kern ((x' + 1) / 2) ((y' + 1) / 2) t - c₀ * kern ((x + 1) / 2) ((y + 1) / 2) t) ^ 2 := by
    intro t ht
    have hh := h_sq_le (c := c) hx.le hy.le hc0 hc1 ht.1 ht.2
    rw [← half_mul x y x' y' t, ← half_sq x y t]
    set w := kern ((x + 1) / 2) ((y + 1) / 2) t
    set w' := kern ((x' + 1) / 2) ((y' + 1) / 2) t
    set q := h0 + h1 * t + h2 * t ^ 2
    have hsq := sq_nonneg (w' - c₀ * w - lam * (w * q))
    have hq : lam ^ 2 * w ^ 2 * q ^ 2 ≤ lam ^ 2 * w ^ 2 * H2 :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    nlinarith [hsq, hq]
  -- integrate it
  have iq := (quad_cont h0 h1 h2).continuousOn (s := uIcc 0 1)
  have im := (kern_integrable ha hb).mul_continuousOn iq
  have ip := (kern_integrable hx hy).mul_continuousOn iq
  have hint := integral_mono_on zero_le_one
    (((im.sub (ip.const_mul c₀)).const_mul (2 * lam)).sub
      ((kern_integrable hx hy).const_mul (lam ^ 2 * H2)))
    (integrable_sq hx hy hx' hy' c₀) hpt
  rw [integral_sub (((im.sub (ip.const_mul c₀)).const_mul (2 * lam)))
      ((kern_integrable hx hy).const_mul (lam ^ 2 * H2)),
    intervalIntegral.integral_const_mul, integral_sub im (ip.const_mul c₀),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIp, hIm,
    defect_eq hx hy hx' hy'] at hint
  change 2 * lam * (X - c₀ * 0) - lam ^ 2 * H2 * B x y ≤ _ at hint
  have key : 2 * lam * (X - c₀ * 0) - lam ^ 2 * H2 * B x y =
      B ((x + x') / 2) ((y + y') / 2) ^ 2 / B x y * kk x y x' y' := by
    simp only [lam, X, kk, H2, σ]
    field_simp
    ring
  rw [key] at hint
  have : B ((x + x') / 2) ((y + y') / 2) ^ 2 / B x y * (1 + kk x y x' y') =
      B ((x + x') / 2) ((y + y') / 2) ^ 2 / B x y +
        B ((x + x') / 2) ((y + y') / 2) ^ 2 / B x y * kk x y x' y' := by ring
  linarith

theorem kk_nonneg (x y x' y' : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ kk x y x' y' := by
  unfold kk; positivity

/-- Steps 1 to 3: the drop of the common score between two equalizer points. -/
theorem sep_moment (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hS : F L x y = H M x y) (hS' : F L x' y' = H M x' y') :
    2 * log (1 + kk x y x' y') ≤ (F L x y - F L x' y') * ((x' - x) + (y' - y)) := by
  have ha : 0 < (x + x') / 2 := by linarith
  have hb : 0 < (y + y') / 2 := by linarith
  have hBp := B_pos hx hy
  have hBp' := B_pos hx' hy'
  have hBm := B_pos ha hb
  have hk := kk_nonneg x y x' y' hx.le hy.le
  have hg := B_grow hx hy hx' hy'
  have hl := log_le_log (by positivity) hg
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) hBp.ne', log_pow] at hl
  have := sep_defect hx hy hx' hy' hS hS'
  push_cast at hl
  linarith

/-- At two equalizer points, the larger `x` has the larger `y`. -/
theorem y_lt (hx : 0 < x) (hy : 0 < y) (hy' : 0 < y') (hxx : x < x')
    (hS : F L x y = H M x y) (hS' : F L x' y' = H M x' y') : y < y' := by
  unfold F H at hS hS'
  have h1 := CrMle.psi_strictMonoOn hx (hx.trans hxx) hxx
  by_contra! hle
  have h2 := CrMle.psi_strictMonoOn.monotoneOn hy' hy hle
  linarith

/-- The separation on a box: `x < x'` in `[lx, X]` at least `d` apart, equal-score `y, y'` in
`[ly, Y]`, with `1/4 + X + Y ≤ Z`. -/
theorem sep_box {lx ly d X Y Z e : ℝ} (hlx : 0 < lx) (hly : 0 < ly) (hd : 0 < d) (he : 0 ≤ e)
    (hx : lx ≤ x) (hxx : x < x') (hx' : x' ≤ X) (hy : ly ≤ y) (hy0' : ly ≤ y') (hy' : y' ≤ Y)
    (hδ : d ≤ x' - x) (hH : 1 / 4 + X + Y ≤ Z) (hbig : e * Z < 1)
    (hc : e < d * ((lx * ly) / (Z ^ 2 * (Z + 1))) ^ 2 / (4 * Z ^ 2))
    (hS : F L x y = H M x y) (hS' : F L x' y' = H M x' y') :
    e < F L x y - F L x' y' := by
  have hx0 : 0 < x := lt_of_lt_of_le hlx hx
  have hy0 : 0 < y := lt_of_lt_of_le hly hy
  have hx0' : 0 < x' := by linarith
  have hy0' : 0 < y' := lt_of_lt_of_le hly hy0'
  have hyy := y_lt hx0 hy0 hy0' hxx hS hS'
  have hm := sep_moment (L := L) (M := M) hx0 hy0 hx0' hy0' hS hS'
  set σ := (x' - x) + (y' - y)
  have hσ0 : d ≤ σ := by simp only [σ]; linarith
  have hσp : 0 < σ := lt_of_lt_of_le hd hσ0
  have hσ1 : σ ≤ Z := by simp only [σ]; linarith
  have hZ : 0 < Z := by linarith
  set K := kk x y x' y' with hKdef
  have hK0 : 0 ≤ K := kk_nonneg x y x' y' hx0.le hy0.le
  have hgain : e * σ < 2 * log (1 + K) := by
    rcases le_or_gt 1 K with h1 | h1
    · have hl : log 2 ≤ log (1 + K) := log_le_log (by norm_num) (by linarith)
      have h2 := Real.log_two_gt_d9
      have : e * σ ≤ e * Z := mul_le_mul_of_nonneg_left hσ1 he
      linarith
    · have ha : lx ≤ (x + x') / 2 := by linarith
      have hb : ly ≤ (y + y') / 2 := by linarith
      have hs : (x + x') / 2 + (y + y') / 2 ≤ Z := by linarith
      have hv : (lx * ly) / (Z ^ 2 * (Z + 1)) ≤ var ((x + x') / 2) ((y + y') / 2) := by
        unfold var; gcongr
      have hHz : 1 / 4 + x + y ≤ Z := by linarith
      have hK : d * ((lx * ly) / (Z ^ 2 * (Z + 1))) ^ 2 / (4 * Z ^ 2) * σ ≤ K := by
        rw [hKdef]; unfold kk
        have e1 : σ ^ 2 * var ((x + x') / 2) ((y + y') / 2) ^ 2 / (4 * (1 / 4 + x + y) ^ 2) =
            σ * var ((x + x') / 2) ((y + y') / 2) ^ 2 / (4 * (1 / 4 + x + y) ^ 2) * σ := by ring
        rw [e1]
        gcongr
      have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + K)
      have e2 : 1 - (1 + K)⁻¹ = K / (1 + K) := by field_simp; ring
      have hhalf : K / 2 ≤ K / (1 + K) := by gcongr; linarith
      have := mul_lt_mul_of_pos_right hc hσp
      linarith
  by_contra! hc'
  have := mul_le_mul_of_nonneg_right hc' hσp.le
  linarith

/-! ### Constants of the bracket -/

set_option exponentiation.threshold 30000 in
theorem c_sum' : (1 : ℝ) / 4 + 2 ^ 1024 + 2 ^ 2101 ≤ 2 ^ 2102 := by norm_num

set_option exponentiation.threshold 30000 in
theorem c_big : (1 : ℝ) / 2 ^ 22300 * 2 ^ 2102 < 1 := by norm_num

set_option exponentiation.threshold 30000 in
theorem c_gain : (1 : ℝ) / 2 ^ 22300 < 1 / 2 ^ 1129 * ((1 / 2 ^ 1075 * (1 / 2 ^ 1077)) /
    ((2 ^ 2102) ^ 2 * (2 ^ 2102 + 1))) ^ 2 / (4 * (2 ^ 2102) ^ 2) := by norm_num

set_option maxRecDepth 200000 in
/-- The separation on the bracket of the C code's binary64 Beta fallback: `x < x'` in
`[2^-1075, 2^1024]` at least `2^-1129` apart, equal-score `y, y'` in `[2^-1077, 2^2101]`.
The common score drops by more than `2^-22300`. -/
theorem beta_sep (hx : 1 / 2 ^ 1075 ≤ x) (hxx : x < x') (hx' : x' ≤ 2 ^ 1024)
    (hy : 1 / 2 ^ 1077 ≤ y) (hy0' : 1 / 2 ^ 1077 ≤ y') (hy' : y' ≤ 2 ^ 2101)
    (hδ : 1 / 2 ^ 1129 ≤ x' - x)
    (hS : F L x y = H M x y) (hS' : F L x' y' = H M x' y') :
    1 / 2 ^ 22300 < F L x y - F L x' y' :=
  sep_box (lx := 1 / 2 ^ 1075) (ly := 1 / 2 ^ 1077) (d := 1 / 2 ^ 1129) (X := 2 ^ 1024)
    (Y := 2 ^ 2101) (Z := 2 ^ 2102) (e := 1 / 2 ^ 22300) (one_div_pos.mpr (pow_pos two_pos _))
    (one_div_pos.mpr (pow_pos two_pos _)) (one_div_pos.mpr (pow_pos two_pos _)) (one_div_pos.mpr (pow_pos two_pos _)).le hx hxx hx' hy
    hy0' hy' hδ c_sum' c_big c_gain hS hS'

/-! ### The bracket for `y` -/

set_option maxRecDepth 200000

/-- A logarithm of a value at least `2^-1074` is at least `-745`. -/
theorem log_floor {t : ℝ} (ht : 1 / 2 ^ 1074 ≤ t) : -745 ≤ log t := by
  have h0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have h1 := log_le_log h0 ht
  rw [one_div, log_inv, log_pow] at h1
  have := Real.log_two_lt_d9
  push_cast at h1
  linarith

/-- Both mean logs of data in `[2^-1074, 1 - 2^-1074]` lie in `[-745, 0]`. -/
theorem mean_range {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} (h : ∀ i, -745 ≤ f i)
    (h' : ∀ i, f i ≤ 0) : -745 ≤ (∑ i, f i) / n ∧ (∑ i, f i) / n ≤ 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · rw [le_div_iff₀ hn']
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  · rw [div_le_iff₀ hn', zero_mul]
    exact Finset.sum_nonpos fun i _ => h' i

theorem meanL_range {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 1 / 2 ^ 1074 ≤ d i)
    (hd' : ∀ i, 1 / 2 ^ 1074 ≤ 1 - d i) : -745 ≤ meanL d ∧ meanL d ≤ 0 := by
  have h0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  refine mean_range hn (fun i => log_floor (hd i)) (fun i => log_nonpos ?_ ?_)
  · exact h0.le.trans (hd i)
  · exact sub_nonneg.mp (h0.le.trans (hd' i))

theorem meanM_range {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 1 / 2 ^ 1074 ≤ d i)
    (hd' : ∀ i, 1 / 2 ^ 1074 ≤ 1 - d i) : -745 ≤ meanM d ∧ meanM d ≤ 0 := by
  have h0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  refine mean_range hn (fun i => log_floor (hd' i)) (fun i => log_nonpos ?_ ?_)
  · exact h0.le.trans (hd' i)
  · exact sub_le_self 1 (h0.le.trans (hd i))

/-- The bracket of FORMATS.md: for `x` in `[2^-1075, 2^1024]` and mean logs in `[-745, 0]`,
the equal-score `y` lies in `[2^-1077, 2^2101]`. -/
theorem y_bracket (hL : -745 ≤ L) (hL0 : L ≤ 0) (hM : -745 ≤ M) (hM0 : M ≤ 0)
    (hx : 1 / 2 ^ 1075 ≤ x) (hx' : x ≤ 2 ^ 1024) (hy : 0 < y) (hS : F L x y = H M x y) :
    1 / 2 ^ 1077 ≤ y ∧ y ≤ 2 ^ 2101 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hd : psi y - psi x = M - L := by unfold F H at hS; linarith
  constructor
  · by_contra! hlt
    have h75 : (1 : ℝ) / 2 ^ 1077 ≤ 1 / 2 ^ 1075 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have hyx : y ≤ x := ((hlt.trans_le h75).trans_le hx).le
    have h1 := CrMle.Fallback.G_half_lip hy hyx
    unfold G at h1
    have hlog : log y ≤ log x := log_le_log hy hyx
    have hiy : 2 ^ 1077 < 1 / y := by
      have := one_div_lt_one_div_of_lt hy hlt
      rwa [one_div_one_div] at this
    have hix : 1 / x ≤ 2 ^ 1075 := by
      have := one_div_le_one_div_of_le (by positivity) hx
      rwa [one_div_one_div] at this
    have hp : (2 : ℝ) ^ 1077 = 4 * 2 ^ 1075 := by
      rw [show 1077 = 2 + 1075 by norm_num, pow_add]; norm_num
    have hb : (745 : ℝ) < 2 ^ 1075 :=
      calc (745 : ℝ) < 2 ^ 10 := by norm_num
        _ ≤ 2 ^ 1075 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [hp] at hiy
    generalize (2 : ℝ) ^ 1075 = P at hiy hix hb
    linarith
  · by_contra! hlt
    have h24 : (2 : ℝ) ^ 1024 ≤ 2 ^ 2101 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hxy : x ≤ y := by
      generalize (2 : ℝ) ^ 2101 = Q at hlt h24
      generalize (2 : ℝ) ^ 1024 = R at hx' h24
      linarith
    have h1 := CrMle.G_strictAntiOn.antitoneOn hx0 (hx0.trans_le hxy) hxy
    unfold G at h1
    have ly : 2101 * log 2 < log y := by
      have := log_lt_log (by positivity) hlt
      rwa [log_pow, Nat.cast_ofNat] at this
    have lx : log x ≤ 1024 * log 2 := by
      have := log_le_log hx0 hx'
      rwa [log_pow, Nat.cast_ofNat] at this
    have := Real.log_two_gt_d9
    linarith

/-- The separation for data: binary64 data in `(0, 1)` lie in `[2^-1074, 1 - 2^-1074]`, so
the bracket for `y` holds and `beta_sep` applies to the mean logs of the sample. -/
theorem beta_sep_data {n : ℕ} (hn : 0 < n) {d : Fin n → ℝ} (hd : ∀ i, 1 / 2 ^ 1074 ≤ d i)
    (hd' : ∀ i, 1 / 2 ^ 1074 ≤ 1 - d i) (hx : 1 / 2 ^ 1075 ≤ x) (hxx : x < x')
    (hx' : x' ≤ 2 ^ 1024) (hδ : 1 / 2 ^ 1129 ≤ x' - x) (hy : 0 < y) (hy' : 0 < y')
    (hS : F (meanL d) x y = H (meanM d) x y) (hS' : F (meanL d) x' y' = H (meanM d) x' y') :
    1 / 2 ^ 22300 < F (meanL d) x y - F (meanL d) x' y' := by
  obtain ⟨hL, hL0⟩ := meanL_range hn hd hd'
  obtain ⟨hM, hM0⟩ := meanM_range hn hd hd'
  have hb := y_bracket hL hL0 hM hM0 hx (hxx.le.trans hx') hy hS
  have hb' := y_bracket hL hL0 hM hM0 (hx.trans hxx.le) hx' hy' hS'
  exact beta_sep hx hxx hx' hb.1 hb'.1 hb'.2 hδ hS hS'

end CrMle.BetaSep
