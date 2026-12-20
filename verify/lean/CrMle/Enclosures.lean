import CrMle.Digamma

/-!
# Enclosures used by the binary64 filters

The binary64 filters of the C code (`src/common/logpoly.h`, `gamma_g.h`, `digamma64.h`) evaluate
`log`, `G = log - ψ` and `ψ` by three exact formulas with truncation errors. This file
proves the formulas and the truncation bounds. The floating-point rounding budgets on top
of them stay hand arguments.

* `log_atanh`, `log_poly`: `log m = 2 atanh z` with `z = (m-1)/(m+1)`, truncated after
  `n` terms, with tail at most `2|z|^(2n+1) / ((2n+1)(1-z²))`. For `m ∈ [3/4, 3/2]` and
  degree 23 the tail is below `2 (1/5)^25 / (25 (1 - 1/25))`.
* `G_shift`, `psi_shift`: the recurrence that shifts an argument `x` to `x + n`.
* `G_bernoulli`: for `y ≥ 16`, `hB (1/y) < G y < hB (1/y) + y^-14 / 12`, where `hB` is the
  Bernoulli expansion through `y^-12`. The proof avoids Binet's integral: the remainder
  telescopes, and each step is a polynomial inequality in `s = 1/y` on `(0, 1/16]`,
  checked with Horner lower bounds.
* `G_lip`: `0 ≤ G x - G y ≤ 1/x - 1/y` for `0 < x ≤ y`, the integrated form of
  `0 < -G' ≤ 1/y²`.
-/

open Real Set Filter Topology Finset

namespace CrMle.Enclosures

/-! ### The logarithm series -/

theorem log_atanh {m : ℝ} (hm : 0 < m) (n : ℕ) :
    |log m - ∑ k ∈ range n, 2 * (1 / (2 * (k : ℝ) + 1)) * ((m - 1) / (m + 1)) ^ (2 * k + 1)| ≤
      2 * |(m - 1) / (m + 1)| ^ (2 * n + 1) /
        ((2 * n + 1) * (1 - ((m - 1) / (m + 1)) ^ 2)) := by
  set z := (m - 1) / (m + 1)
  have hm1 : 0 < m + 1 := by linarith
  have hz : |z| < 1 := by
    rw [abs_lt]; constructor
    · rw [lt_div_iff₀ hm1]; linarith
    · rw [div_lt_iff₀ hm1]; linarith
  have hz2 : z ^ 2 < 1 := by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg z) hz two_ne_zero
  have hsum := hasSum_log_sub_log_of_abs_lt_one hz
  have e : log (1 + z) - log (1 - z) = log m := by
    have h1 : 0 < 1 + z := by linarith [neg_abs_le z]
    have h2 : 0 < 1 - z := by linarith [le_abs_self z]
    rw [← log_div h1.ne' h2.ne']
    congr 1
    simp only [z]; field_simp; ring
  rw [e] at hsum
  have htail := (hasSum_nat_add_iff' n).mpr hsum
  set c := 2 * |z| ^ (2 * n + 1) / (2 * n + 1)
  have hg : HasSum (fun k : ℕ => c * (z ^ 2) ^ k) (c * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg z) hz2).mul_left c
  have hb := htail.norm_le_of_bounded hg fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos two_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * ((k + n : ℕ) : ℝ) + 1))]
    have hp : |z| ^ (2 * (k + n) + 1) = |z| ^ (2 * n + 1) * (z ^ 2) ^ k := by
      rw [← sq_abs z]; ring
    rw [hp]
    have hd : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * n + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (|z| ^ (2 * n + 1) * (z ^ 2) ^ k)
        ≤ 2 * (1 / (2 * n + 1)) * (|z| ^ (2 * n + 1) * (z ^ 2) ^ k) := by gcongr
      _ = c * (z ^ 2) ^ k := by simp only [c]; ring
  rw [Real.norm_eq_abs] at hb
  refine hb.trans (le_of_eq ?_)
  have : 0 < 1 - z ^ 2 := by linarith
  simp only [c]; field_simp

/-- The reduced logarithm of `logpoly.h`: degree 23 on `[3/4, 3/2]`. -/
theorem log_poly {m : ℝ} (h1 : 3 / 4 ≤ m) (h2 : m ≤ 3 / 2) :
    |log m - ∑ k ∈ range 12, 2 * (1 / (2 * (k : ℝ) + 1)) * ((m - 1) / (m + 1)) ^ (2 * k + 1)| ≤
      2 * (1 / 5) ^ 25 / (25 * (1 - 1 / 25)) := by
  have hm : 0 < m := by linarith
  refine (log_atanh hm 12).trans ?_
  set z := (m - 1) / (m + 1)
  have hz : |z| ≤ 1 / 5 := by
    have hm1 : 0 < m + 1 := by linarith
    rw [abs_le]; constructor
    · rw [le_div_iff₀ hm1]; linarith
    · rw [div_le_iff₀ hm1]; linarith
  have hz2 : z ^ 2 ≤ 1 / 25 := by
    rw [← sq_abs]; nlinarith [abs_nonneg z]
  norm_num
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  have : |z| ^ 25 ≤ (1 / 5) ^ 25 := pow_le_pow_left₀ (abs_nonneg z) hz 25
  have h0 : 0 ≤ |z| ^ 25 := by positivity
  nlinarith

/-! ### Shifting the argument -/

theorem G_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    G x = ∑ j ∈ range n, 1 / (x + j) + (log x - log (x + n)) + G (x + n) := by
  have := psi_add_nat hx n
  unfold G; linarith

theorem psi_shift {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi x = log (x + n) - G (x + n) - ∑ j ∈ range n, 1 / (x + j) := by
  have := psi_add_nat hx n
  unfold G; linarith

/-! ### Horner lower bounds for polynomials on `[0, c]` -/

/-- `hor [q₀, q₁, …] s = q₀ + s (q₁ + s (…))`. -/
noncomputable def hor : List ℚ → ℝ → ℝ
  | [], _ => 0
  | q :: qs, s => q + s * hor qs s

/-- A lower bound for `hor qs` on `[0, c]`, by interval Horner evaluation. -/
def hlb (c : ℚ) : List ℚ → ℚ
  | [] => 0
  | q :: qs => q + min 0 (c * hlb c qs)

theorem hlb_le {c : ℚ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ c) :
    ∀ qs : List ℚ, (hlb c qs : ℝ) ≤ hor qs s
  | [] => by simp [hlb, hor]
  | q :: qs => by
    have ih := hlb_le hs0 hs qs
    simp only [hlb, hor]
    push_cast
    have : min 0 ((c : ℝ) * hlb c qs) ≤ s * hor qs s := by
      rcases le_total 0 ((hlb c qs : ℚ) : ℝ) with h | h
      · exact (min_le_left _ _).trans (mul_nonneg hs0 (h.trans ih))
      · refine (min_le_right _ _).trans ?_
        calc (c : ℝ) * hlb c qs ≤ s * hlb c qs := mul_le_mul_of_nonpos_right hs h
          _ ≤ s * hor qs s := mul_le_mul_of_nonneg_left ih hs0
    linarith

/-! ### The Bernoulli expansion of `G` -/

/-- `r/2 + Σ_{k=1}^{6} B_{2k} r^{2k} / (2k)`, the expansion of `G (1/r)` through `r^12`. -/
noncomputable def hB (r : ℝ) : ℝ :=
  r / 2 + r ^ 2 / 12 - r ^ 4 / 120 + r ^ 6 / 252 - r ^ 8 / 240 + r ^ 10 / 132 -
    691 * r ^ 12 / 32760

theorem continuous_hB : Continuous hB := by unfold hB; fun_prop

def qI : List ℚ :=
  [7 / 6, 91 / 12, 3951 / 170, 6623 / 153, 460813 / 10710, -1940731 / 42840,
    -1364439 / 3740, -24407689 / 22440, -4115669 / 1870, -444182617 / 134640,
    -3289450183 / 875160, -3650211143 / 1113840, -28863607 / 13260, -6193633 / 5712,
    -160267 / 408, -399137 / 4080, -3823 / 255, -16 / 15]

def qII : List ℚ :=
  [3617 / 510, 116267 / 3060, 100610 / 1071, 4344769 / 42840, -1410467 / 11220,
    -17896573 / 22440, -1779499 / 935, -407143859 / 134640, -3091574753 / 875160,
    -3477046813 / 1113840, -27753499 / 13260, -30018383 / 28560, -260931 / 680,
    -392927 / 4080, -3793 / 255, -16 / 15]

/-- The 17-term alternating sum `Σ (-s)^(i+1)/(i+1)`, which is `-log(1+s)` up to `s^18`. -/
noncomputable def lsum (s : ℝ) : ℝ := ∑ i ∈ range 17, (-s) ^ (i + 1) / (i + 1)

theorem lsum_bound {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 16) :
    |lsum s + log (1 + s)| ≤ 16 / 15 * s ^ 18 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -s)
    (by rw [abs_neg, abs_of_pos hs0]; linarith) 17
  rw [abs_neg, abs_of_pos hs0, sub_neg_eq_add] at h
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 < s ^ 18 := by positivity
  nlinarith

theorem polyI {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 16) :
    0 < s + lsum s - 16 / 15 * s ^ 18 - hB s + hB (s / (1 + s)) := by
  have h1 : 0 < 1 + s := by linarith
  have key : (1 + s) ^ 14 * (s + lsum s - 16 / 15 * s ^ 18 - hB s + hB (s / (1 + s))) =
      s ^ 15 * hor qI s := by
    simp only [lsum, hB, qI, hor, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    field_simp
    ring
  have hq : (0 : ℝ) < hor qI s := by
    have := hlb_le hs0.le (c := 1 / 16) (by push_cast; exact hs) qI
    have e : hlb (1 / 16) qI = 7 / 6 := by norm_num [hlb, qI]
    rw [e] at this; push_cast at this; linarith
  have : 0 < (1 + s) ^ 14 * (s + lsum s - 16 / 15 * s ^ 18 - hB s + hB (s / (1 + s))) := by
    rw [key]; positivity
  exact pos_of_mul_pos_right this (by positivity)

theorem polyII {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 16) :
    0 < hB s - hB (s / (1 + s)) + (s ^ 14 - (s / (1 + s)) ^ 14) / 12 - s - lsum s -
      16 / 15 * s ^ 18 := by
  have h1 : 0 < 1 + s := by linarith
  have key : (1 + s) ^ 14 * (hB s - hB (s / (1 + s)) + (s ^ 14 - (s / (1 + s)) ^ 14) / 12 - s -
      lsum s - 16 / 15 * s ^ 18) = s ^ 17 * hor qII s := by
    simp only [lsum, hB, qII, hor, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    field_simp
    ring
  have hq : (0 : ℝ) < hor qII s := by
    have := hlb_le hs0.le (c := 1 / 16) (by push_cast; exact hs) qII
    have e : hlb (1 / 16) qII = 3617 / 510 := by norm_num [hlb, qII]
    rw [e] at this; push_cast at this; linarith
  have : 0 < (1 + s) ^ 14 * (hB s - hB (s / (1 + s)) + (s ^ 14 - (s / (1 + s)) ^ 14) / 12 -
      s - lsum s - 16 / 15 * s ^ 18) := by
    rw [key]; positivity
  exact pos_of_mul_pos_right this (by positivity)

/-- One step of the lower remainder `G y - hB (1/y)`. -/
theorem stepI {y : ℝ} (hy : 16 ≤ y) : 0 < gstep y - hB (1 / y) + hB (1 / (y + 1)) := by
  have hy0 : 0 < y := by linarith
  set s := 1 / y
  have hs0 : 0 < s := by positivity
  have hs : s ≤ 1 / 16 := by simp only [s]; exact one_div_le_one_div_of_le (by norm_num) hy
  have hv : 1 / (y + 1) = s / (1 + s) := by simp only [s]; field_simp
  have hg : gstep y = s - log (1 + s) := rfl
  have hl := (abs_le.mp (lsum_bound hs0 hs)).2
  have := polyI hs0 hs
  rw [hg, hv]; linarith

/-- One step of the upper remainder `hB (1/y) + y^-14/12 - G y`. -/
theorem stepII {y : ℝ} (hy : 16 ≤ y) :
    0 < hB (1 / y) + (1 / y) ^ 14 / 12 - (hB (1 / (y + 1)) + (1 / (y + 1)) ^ 14 / 12) -
      gstep y := by
  have hy0 : 0 < y := by linarith
  set s := 1 / y
  have hs0 : 0 < s := by positivity
  have hs : s ≤ 1 / 16 := by simp only [s]; exact one_div_le_one_div_of_le (by norm_num) hy
  have hv : 1 / (y + 1) = s / (1 + s) := by simp only [s]; field_simp
  have hg : gstep y = s - log (1 + s) := rfl
  have hl := (abs_le.mp (lsum_bound hs0 hs)).1
  have := polyII hs0 hs
  rw [hg, hv]; linarith

theorem nonneg_of_anti {f : ℝ → ℝ} {z : ℝ} (hstep : ∀ n : ℕ, f (z + n + 1) ≤ f (z + n))
    (hlim : Tendsto (fun n : ℕ => f (z + n)) atTop (𝓝 0)) : 0 ≤ f z := by
  have : ∀ n : ℕ, f (z + n) ≤ f z := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc]; exact (hstep n).trans ih
  exact le_of_tendsto' hlim this

theorem tendsto_inv_add {y : ℝ} : Tendsto (fun n : ℕ => 1 / (y + n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => y + n) atTop atTop :=
    tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop
  simp only [one_div]
  exact h.inv_tendsto_atTop

theorem tendsto_hB {y : ℝ} : Tendsto (fun n : ℕ => hB (1 / (y + n))) atTop (𝓝 0) := by
  have := (continuous_hB.tendsto 0).comp (tendsto_inv_add (y := y))
  rwa [show hB 0 = 0 by simp [hB]] at this

/-- The Bernoulli expansion of `G` through `y^-12` with its error bound, for `y ≥ 16`. -/
theorem G_bernoulli {y : ℝ} (hy : 16 ≤ y) :
    hB (1 / y) < G y ∧ G y < hB (1 / y) + (1 / y) ^ 14 / 12 := by
  have hpos : ∀ n : ℕ, 0 < y + n := fun n => by positivity
  have h16 : ∀ n : ℕ, 16 ≤ y + n := fun n => by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hpow : ∀ z : ℝ, Tendsto (fun n : ℕ => (1 / (z + n)) ^ 14) atTop (𝓝 0) := fun z => by
    simpa using (tendsto_inv_add (y := z)).pow 14
  constructor
  · have hR := nonneg_of_anti (f := fun z => G z - hB (1 / z)) (z := y + 1)
      (fun n => by
        rw [show y + 1 + n + 1 = y + n + 1 + 1 by ring, show y + 1 + n = y + n + 1 by ring]
        have e2 := G_sub_G_add_one (by linarith [hpos n] : 0 < y + n + 1)
        have := stepI (by linarith [h16 n] : 16 ≤ y + n + 1)
        linarith)
      (by
        have := (tendsto_G_add_nat (x := y + 1) (by linarith)).sub
          (tendsto_hB (y := y + 1))
        simpa using this)
    have e := G_sub_G_add_one (by linarith : 0 < y)
    have := stepI hy
    linarith
  · have hU := nonneg_of_anti (f := fun z => hB (1 / z) + (1 / z) ^ 14 / 12 - G z) (z := y + 1)
      (fun n => by
        rw [show y + 1 + n + 1 = y + n + 1 + 1 by ring, show y + 1 + n = y + n + 1 by ring]
        have e2 := G_sub_G_add_one (by linarith [hpos n] : 0 < y + n + 1)
        have := stepII (by linarith [h16 n] : 16 ≤ y + n + 1)
        linarith)
      (by
        have := ((tendsto_hB (y := y + 1)).add ((hpow (y + 1)).div_const 12)).sub
          (tendsto_G_add_nat (x := y + 1) (by linarith))
        simpa using this)
    have e := G_sub_G_add_one (by linarith : 0 < y)
    have := stepII hy
    linarith

/-! ### `G` is `1/x`-Lipschitz in the right sense -/

theorem kk_mono : MonotoneOn (fun w : ℝ => 1 / (w + 1) - log (w + 1) + log w) (Ioi 0) := by
  have hd : ∀ w : ℝ, 0 < w → HasDerivAt (fun w : ℝ => 1 / (w + 1) - log (w + 1) + log w)
      (-1 / (w + 1) ^ 2 - 1 / (w + 1) + 1 / w) w := by
    intro w hw
    have h1 : w + 1 ≠ 0 := by linarith
    have := ((((hasDerivAt_id' w).add_const 1).inv h1).sub
      (((hasDerivAt_id' w).add_const 1).log h1)).add (hasDerivAt_log hw.ne')
    convert this using 1
    · ext w; simp [one_div]
    · field_simp
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun w hw => (hd w hw).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    exact fun w hw => (hd w hw).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro w hw
    have hw : 0 < w := hw
    rw [(hd w hw).deriv]
    have e : -1 / (w + 1) ^ 2 - 1 / (w + 1) + 1 / w = 1 / (w * (w + 1) ^ 2) := by
      field_simp; ring
    rw [e]; positivity

theorem hasSum_tele {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ => 1 / (x + m) - 1 / (x + m + 1)) (1 / x) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
    have : 0 < x + m := by positivity
    rw [sub_nonneg]; exact one_div_le_one_div_of_le this (by linarith))]
  have e : ∀ n : ℕ, ∑ m ∈ range n, (1 / (x + m) - 1 / (x + m + 1)) = 1 / x - 1 / (x + n) := by
    intro n
    have := Finset.sum_range_sub' (fun m : ℕ => 1 / (x + m)) n
    simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => by ring_nf
  simp only [e]
  simpa using (tendsto_const_nhds (x := 1 / x)).sub (tendsto_inv_add (y := x))

/-- `0 ≤ G x - G y ≤ 1/x - 1/y` for `0 < x ≤ y`. -/
theorem G_lip {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : 0 ≤ G x - G y ∧ G x - G y ≤ 1 / x - 1 / y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  refine ⟨sub_nonneg.mpr (G_strictAntiOn.antitoneOn hx hy hxy), ?_⟩
  have term : ∀ w : ℝ, 0 < w →
      gstep w - (1 / w - 1 / (w + 1)) = 1 / (w + 1) - log (w + 1) + log w := by
    intro w hw
    unfold gstep
    rw [show 1 + 1 / w = (w + 1) / w by field_simp, log_div (by linarith) hw.ne']
    ring
  have hX := (hasSum_G hx).sub (hasSum_tele hx)
  have hY := (hasSum_G hy).sub (hasSum_tele hy)
  have hle := hasSum_le (fun m : ℕ => by
    have h1 : 0 < x + m := by positivity
    have h2 : 0 < y + m := by positivity
    show gstep (x + m) - (1 / (x + m) - 1 / (x + m + 1)) ≤
      gstep (y + m) - (1 / (y + m) - 1 / (y + m + 1))
    rw [term _ h1, term _ h2]
    exact kk_mono (show x + (m : ℝ) ∈ Set.Ioi (0 : ℝ) from h1) (show y + (m : ℝ) ∈ Set.Ioi (0 : ℝ) from h2)
      (by linarith : x + (m : ℝ) ≤ y + m)) hX hY
  linarith

end CrMle.Enclosures
