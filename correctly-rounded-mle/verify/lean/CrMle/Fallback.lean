import CrMle.Enclosures
import CrMle.Format

/-!
# Why the Gamma fallback stops

On its last pass the MPFR fallback of `cr_gamma_fit` tests the two neighbouring encodings
of an undecided midpoint. This file proves the separation that makes those tests
decisive (GAMMA.md, "Why the MPFR fallback stops", steps 4 and 6):

* `G_half_lip`: `(1/x - 1/y)/2 ≤ G x - G y` for `0 < x ≤ y`, the integrated form of
  `1/(2q²) ≤ -G'(q)`. With `G_lip` this is `1/(2q²) ≤ -G' ≤ 1/q²`.
* `Format.half_gap`, `Format.gap_lo`, `Format.gap_hi`: a midpoint and each neighbour differ
  by `2^(expo - 1)`, at least `2^-(p+1)` times the larger of the two.
* `sep_mul`, `sep_div`: with the test arguments `q = c z` (shape `c = 1`, rate `c = m`) or
  `q = c / z` (scale), the residuals at a midpoint and at either neighbour differ by at
  least `1 / (2^(p+2) Q)` when every argument is at most `Q`.
* `decisive`: if the midpoint enclosure contains zero and every enclosure has width at
  most `w`, a separation `σ > 2 w` makes both neighbour tests strict.
* `binary64_sep`: the numbers of GAMMA.md, `2^-2155` for `Q = 2^2099`.

The error accumulation of MPFR at 8192 bits (step 5) stays a hand argument.
-/

open Real Set Filter Topology Finset CrMle.Enclosures

namespace CrMle

/-! ### Format spacing -/

namespace Format

variable (f : Format)

theorem half_gap (k : ℕ) :
    f.mid k - f.val k = 2 ^ (f.expo k - 1) ∧ f.val (k + 1) - f.mid k = 2 ^ (f.expo k - 1) := by
  have hv := f.decode_val k
  have hm := f.decode_mid k
  have e : (2 : ℝ) ^ f.expo k = 2 * 2 ^ (f.expo k - 1) := by
    rw [← zpow_one_add₀ two_ne_zero]; ring_nf
  have h1 : f.mid k - f.val k = 2 ^ (f.expo k - 1) := by rw [hv, hm, e]; ring
  refine ⟨h1, ?_⟩
  have : f.val (k + 1) = 2 * f.mid k - f.val k := by unfold mid; ring
  rw [this]; linarith

theorem two_P : 2 * (f.P : ℝ) = 2 ^ f.p := by
  unfold P
  push_cast
  rw [← pow_succ']
  congr 1
  have := f.two_le_p; omega

theorem gap_lo (k : ℕ) : f.mid k / 2 ^ (f.p + 1) ≤ f.mid k - f.val k := by
  rw [(f.half_gap k).1, div_le_iff₀ (by positivity), f.decode_mid k]
  have hb : ((2 * f.sig k + 1 : ℕ) : ℝ) ≤ 2 ^ (f.p + 1) := by
    exact_mod_cast (f.mid_bits k).le
  push_cast at hb
  have : (0 : ℝ) < 2 ^ (f.expo k - 1) := by positivity
  nlinarith

theorem gap_hi (k : ℕ) : f.val (k + 1) / 2 ^ (f.p + 1) ≤ f.val (k + 1) - f.mid k := by
  have h := f.half_gap k
  have hv : f.val (k + 1) = (2 * f.sig k + 2) * 2 ^ (f.expo k - 1) := by
    have := f.decode_mid k; linarith [h.2]
  rw [h.2, div_le_iff₀ (by positivity), hv]
  have hs : (f.sig k : ℝ) + 1 ≤ 2 * f.P := by exact_mod_cast f.sig_lt k
  rw [f.two_P] at hs
  have : (0 : ℝ) < 2 ^ (f.expo k - 1) := by positivity
  rw [pow_succ]
  nlinarith

theorem val_pos {k : ℕ} (hk : 0 < k) : 0 < f.val k := by
  have := f.val_strictMono hk; rwa [f.val_zero] at this

end Format

namespace Fallback

/-! ### The trapezoidal bound on `G` -/

theorem jj_anti :
    AntitoneOn (fun w : ℝ => 1 / 2 * w⁻¹ + 1 / 2 * (w + 1)⁻¹ - log (w + 1) + log w) (Ioi 0) := by
  have hd : ∀ w : ℝ, 0 < w →
      HasDerivAt (fun w : ℝ => 1 / 2 * w⁻¹ + 1 / 2 * (w + 1)⁻¹ - log (w + 1) + log w)
        (-1 / (2 * w ^ 2 * (w + 1) ^ 2)) w := by
    intro w hw
    have h1 : w + 1 ≠ 0 := by linarith
    have := (((((hasDerivAt_id' w).inv hw.ne').const_mul (1 / 2)).add
      ((((hasDerivAt_id' w).add_const 1).inv h1).const_mul (1 / 2))).sub
      (((hasDerivAt_id' w).add_const 1).log h1)).add (hasDerivAt_log hw.ne')
    convert this using 1
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · exact fun w hw => (hd w hw).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun w hw => (hd w hw).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro w hw
    have hw : 0 < w := hw
    rw [(hd w hw).deriv]
    have : 0 < 2 * w ^ 2 * (w + 1) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) this.le

/-- `(1/x - 1/y)/2 ≤ G x - G y` for `0 < x ≤ y`. -/
theorem G_half_lip {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : (1 / x - 1 / y) / 2 ≤ G x - G y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have term : ∀ w : ℝ, 0 < w → gstep w - (1 / w - 1 / (w + 1)) / 2 =
      1 / 2 * w⁻¹ + 1 / 2 * (w + 1)⁻¹ - log (w + 1) + log w := by
    intro w hw
    unfold gstep
    rw [show 1 + 1 / w = (w + 1) / w by field_simp, log_div (by linarith) hw.ne']
    ring
  have hX := (hasSum_G hx).sub ((hasSum_tele hx).div_const 2)
  have hY := (hasSum_G hy).sub ((hasSum_tele hy).div_const 2)
  have hle := hasSum_le (fun m : ℕ => by
    have h1 : 0 < x + m := by positivity
    have h2 : 0 < y + m := by positivity
    show gstep (y + m) - (1 / (y + m) - 1 / (y + m + 1)) / 2 ≤
      gstep (x + m) - (1 / (x + m) - 1 / (x + m + 1)) / 2
    rw [term _ h1, term _ h2]
    exact jj_anti (show x + (m : ℝ) ∈ Set.Ioi (0 : ℝ) from h1)
      (show y + (m : ℝ) ∈ Set.Ioi (0 : ℝ) from h2) (by linarith : x + (m : ℝ) ≤ y + m)) hY hX
  linarith

/-- Relative separation `ε` of two arguments gives a residual gap `ε / (2 Q)`. -/
theorem G_sep {q q' Q ε : ℝ} (hq : 0 < q) (hqq : q < q') (hQ : q ≤ Q) (hε : 0 ≤ ε)
    (hrel : ε * q' ≤ q' - q) : ε / (2 * Q) ≤ G q - G q' := by
  have h := G_half_lip hq hqq.le
  have hq' : 0 < q' := hq.trans hqq
  refine le_trans ?_ h
  have e : (1 / q - 1 / q') / 2 = (q' - q) / (2 * q * q') := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by positivity)]
  have : ε * (2 * q * q') ≤ ε * (2 * Q * q') := by gcongr
  nlinarith

/-! ### The neighbour tests -/

/-- Arguments `q = c z`: shape (`c = 1`) and rate (`c = m`). -/
theorem sep_mul (f : Format) {k : ℕ} (hk : 0 < k) {c Q : ℝ} (hc : 0 < c)
    (hQ : c * f.val (k + 1) ≤ Q) :
    1 / (2 ^ (f.p + 2) * Q) ≤ G (c * f.val k) - G (c * f.mid k) ∧
      1 / (2 ^ (f.p + 2) * Q) ≤ G (c * f.mid k) - G (c * f.val (k + 1)) := by
  have hv := f.val_pos hk
  have h1 := f.val_lt_mid k
  have h2 := f.mid_lt_val k
  have e : 1 / (2 ^ (f.p + 2) * Q) = 1 / 2 ^ (f.p + 1) / (2 * Q) := by
    rw [pow_succ]; field_simp
  have hε : (0 : ℝ) ≤ 1 / 2 ^ (f.p + 1) := by positivity
  rw [e]
  constructor
  · refine G_sep (mul_pos hc hv) (mul_lt_mul_of_pos_left h1 hc) ?_ hε ?_
    · exact le_trans (mul_le_mul_of_nonneg_left (h1.trans h2).le hc.le) hQ
    · have := f.gap_lo k
      have : 1 / 2 ^ (f.p + 1) * f.mid k ≤ f.mid k - f.val k := by
        rw [one_div_mul_eq_div]; exact this
      nlinarith
  · refine G_sep (mul_pos hc (hv.trans h1)) (mul_lt_mul_of_pos_left h2 hc) ?_ hε ?_
    · exact le_trans (mul_le_mul_of_nonneg_left h2.le hc.le) hQ
    · have := f.gap_hi k
      have : 1 / 2 ^ (f.p + 1) * f.val (k + 1) ≤ f.val (k + 1) - f.mid k := by
        rw [one_div_mul_eq_div]; exact this
      nlinarith

/-- Arguments `q = c / z`: scale (`c = m`). -/
theorem sep_div (f : Format) {k : ℕ} (hk : 0 < k) {c Q : ℝ} (hc : 0 < c)
    (hQ : c / f.val k ≤ Q) :
    1 / (2 ^ (f.p + 2) * Q) ≤ G (c / f.val (k + 1)) - G (c / f.mid k) ∧
      1 / (2 ^ (f.p + 2) * Q) ≤ G (c / f.mid k) - G (c / f.val k) := by
  have hv := f.val_pos hk
  have h1 := f.val_lt_mid k
  have h2 := f.mid_lt_val k
  have hm : 0 < f.mid k := hv.trans h1
  have hv1 : 0 < f.val (k + 1) := hm.trans h2
  have e : 1 / (2 ^ (f.p + 2) * Q) = 1 / 2 ^ (f.p + 1) / (2 * Q) := by
    rw [pow_succ]; field_simp
  have hε : (0 : ℝ) ≤ 1 / 2 ^ (f.p + 1) := by positivity
  have hdiv : ∀ {z z' : ℝ}, 0 < z → z < z' → c / z' < c / z := fun hz hzz =>
    div_lt_div_of_pos_left hc hz hzz
  have hQm : c / f.mid k ≤ Q := le_trans (div_le_div_of_nonneg_left hc.le hv h1.le) hQ
  rw [e]
  constructor
  · refine G_sep (div_pos hc hv1) (hdiv hm h2) ?_ hε ?_
    · exact le_trans (div_le_div_of_nonneg_left hc.le hm h2.le) hQm
    · have g := f.gap_hi k
      rw [div_le_iff₀ (by positivity)] at g
      rw [div_sub_div _ _ hm.ne' hv1.ne', le_div_iff₀ (by positivity)]
      have : 0 < c / f.mid k := by positivity
      field_simp
      nlinarith
  · refine G_sep (div_pos hc hm) (hdiv hv h1) hQm hε ?_
    · have g := f.gap_lo k
      rw [div_le_iff₀ (by positivity)] at g
      rw [div_sub_div _ _ hv.ne' hm.ne', le_div_iff₀ (by positivity)]
      field_simp
      nlinarith

/-- Step 6: a separation larger than twice the enclosure width makes both neighbour
tests strict when the midpoint test is undecided. `ra, rm, rb` are the residuals at the
lower neighbour, the midpoint and the upper neighbour. -/
theorem decisive {ra rm rb σ w la ha lm hm lb hb : ℝ}
    (hsa : σ ≤ ra - rm) (hsb : σ ≤ rm - rb)
    (hmenc : lm ≤ rm ∧ rm ≤ hm) (hund : lm ≤ 0 ∧ 0 ≤ hm) (hwm : hm - lm ≤ w)
    (haenc : la ≤ ra ∧ ra ≤ ha) (hwa : ha - la ≤ w)
    (hbenc : lb ≤ rb ∧ rb ≤ hb) (hwb : hb - lb ≤ w) (hσ : 2 * w < σ) :
    0 < la ∧ hb < 0 := by
  constructor <;> linarith [hmenc.1, hmenc.2, hund.1, hund.2, haenc.1, haenc.2, hbenc.1, hbenc.2]

set_option maxRecDepth 4000 in
/-- The binary64 numbers of GAMMA.md: arguments at most `2^2099` give a residual gap of
at least `2^-2155` between a midpoint and either neighbour. -/
theorem binary64_sep {k : ℕ} (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    (hQ : c * binary64.val (k + 1) ≤ 2 ^ 2099) :
    (1 : ℝ) / 2 ^ 2155 ≤ G (c * binary64.val k) - G (c * binary64.mid k) ∧
      (1 : ℝ) / 2 ^ 2155 ≤
        G (c * binary64.mid k) - G (c * binary64.val (k + 1)) := by
  have h := sep_mul binary64 hk hc hQ
  have hp : binary64.p = 53 := rfl
  rw [hp] at h
  have e : (1 : ℝ) / 2 ^ 2155 ≤ 1 / (2 ^ (53 + 2) * 2 ^ 2099) := by
    rw [← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact ⟨e.trans h.1, e.trans h.2⟩

end Fallback

end CrMle
