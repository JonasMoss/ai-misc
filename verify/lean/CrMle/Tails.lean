import CrMle.Digamma
import CrMle.Format

/-!
# The reciprocal tails of the binary32 shape function

For a positive finite binary32 statistic `d`, the shape is the root `a` of
`G a = d`, rounded to binary32. In the two tails of the input range the root is so
close to an exactly computable rational `r` that no rounding boundary separates them,
so rounding `r` is rounding `a`:

* `shape_small`: `0 < d ≤ 2^-51` (words `1 .. 76 · 2^23`), `r = 1 / (2 d)`.
* `shape_large`: `d ≥ 2^58` (words `185 · 2^23 .. inf - 1`), `r = 1 / d`.
* `tail_words`: these are 1,224,736,768 inputs.

The ingredients:

* `G_ge_half`, `G_le_half`, `G_le_inv`: `1/(2x) ≤ G x ≤ 1/(2x - 1)` and `G x ≤ 1/x`,
  from the series of `G` and two logarithm inequalities proved by derivatives. They
  replace Binet's bounds in SHAPE.md.
* `small_tail`, `large_tail`: `|a - r| < r / 2^50`.
* `sep`: if `N` is odd and `N > 1` then `N · 2^s` is at least `r / (2 N M)` from
  `r = 2^t / M`, because `N M` is not a power of two.
* `mid_far`: every binary32 midpoint but the first is more than `r / 2^50` from such an
  `r` with `M < 2^24`.
-/

open Real Set Filter Topology

namespace CrMle.Tails

/-! ### Two logarithm inequalities -/

theorem nonneg_of_deriv {φ φ' : ℝ → ℝ} (h1 : φ 1 = 0)
    (hd : ∀ y, 0 < y → HasDerivAt φ (φ' y) y) (hpos : ∀ y, 1 < y → 0 ≤ φ' y)
    {y : ℝ} (hy : 1 ≤ y) : 0 ≤ φ y := by
  have hmono : MonotoneOn φ (Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · exact fun y hy => (hd y (by linarith [mem_Ici.mp hy])).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun y hy => (hd y (by linarith [mem_Ioi.mp hy])).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      rw [(hd y (by linarith [mem_Ioi.mp hy])).deriv]
      exact hpos y hy
  have := hmono (mem_Ici.mpr le_rfl : (1 : ℝ) ∈ Ici 1) (mem_Ici.mpr hy) hy
  linarith

theorem log_le_half {y : ℝ} (hy : 1 ≤ y) : log y ≤ (y - y⁻¹) / 2 := by
  have := nonneg_of_deriv (φ := fun y => (y - y⁻¹) / 2 - log y)
    (φ' := fun y => (1 - -(y ^ 2)⁻¹) / 2 - y⁻¹) (by simp)
    (fun y hy => (((hasDerivAt_id' y).sub (hasDerivAt_inv hy.ne')).div_const 2).sub
      (hasDerivAt_log hy.ne'))
    (fun y hy => by
      have hy0 : y ≠ 0 := by linarith
      have e : (1 - -(y ^ 2)⁻¹) / 2 - y⁻¹ = (1 - y⁻¹) ^ 2 / 2 := by field_simp; ring
      simp only [e]; positivity) hy
  linarith

theorem log_ge_two {y : ℝ} (hy : 1 ≤ y) : 2 * (y - 1) / (y + 1) ≤ log y := by
  have := nonneg_of_deriv (φ := fun y => log y - 2 * (y - 1) / (y + 1))
    (φ' := fun y => y⁻¹ - (2 * (y + 1) - 2 * (y - 1) * 1) / (y + 1) ^ 2) (by simp)
    (fun y hy => (hasDerivAt_log hy.ne').sub
      ((((hasDerivAt_id' y).sub_const 1).const_mul 2).div ((hasDerivAt_id' y).add_const 1)
        (by linarith)) |>.congr_deriv (by ring))
    (fun y hy => by
      have hy0 : y ≠ 0 := by linarith
      have hy1 : y + 1 ≠ 0 := by linarith
      have e : y⁻¹ - (2 * (y + 1) - 2 * (y - 1) * 1) / (y + 1) ^ 2 =
          (y - 1) ^ 2 / (y * (y + 1) ^ 2) := by field_simp; ring
      simp only [e]
      have : 0 < y := by linarith
      positivity) hy
  linarith

/-! ### Bounds on `G` -/

theorem gstep_ge {y : ℝ} (hy : 0 < y) : 1 / (2 * y) - 1 / (2 * (y + 1)) ≤ gstep y := by
  have hY : 1 ≤ 1 + 1 / y := by have : 0 < 1 / y := by positivity
                                linarith
  have h := log_le_half hY
  have e : (1 + 1 / y - (1 + 1 / y)⁻¹) / 2 = 1 / y - (1 / (2 * y) - 1 / (2 * (y + 1))) := by
    field_simp; ring
  unfold gstep; linarith

theorem gstep_le {y : ℝ} (hy : 1 / 2 < y) :
    gstep y ≤ 1 / (2 * y - 1) - 1 / (2 * (y + 1) - 1) := by
  have hy0 : 0 < y := by linarith
  have hY : 1 ≤ 1 + 1 / y := by have : 0 < 1 / y := by positivity
                                linarith
  have h := log_ge_two hY
  have e1 : 2 * (1 + 1 / y - 1) / (1 + 1 / y + 1) = 2 / (2 * y + 1) := by field_simp; ring
  have h2 : 0 < 2 * y - 1 := by linarith
  have hp : 0 < 2 * y + 1 := by linarith
  have k1 : 1 / y - 2 / (2 * y + 1) = 1 / (y * (2 * y + 1)) := by field_simp; ring
  have k2 : 1 / (2 * y - 1) - 1 / (2 * (y + 1) - 1) = 2 / ((2 * y - 1) * (2 * y + 1)) := by
    rw [show 2 * (y + 1) - 1 = 2 * y + 1 by ring]
    rw [div_sub_div _ _ h2.ne' hp.ne']; ring
  have k3 : 1 / (y * (2 * y + 1)) ≤ 2 / ((2 * y - 1) * (2 * y + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos h2 hp)]; nlinarith
  unfold gstep; linarith

theorem tendsto_inv_two_add {x : ℝ} (c : ℝ) :
    Tendsto (fun n : ℕ => 1 / (2 * (x + n) - c)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 2 * (x + n)) atTop atTop :=
    Tendsto.const_mul_atTop two_pos (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => 2 * (x + n) - c) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-c) h1
  simp only [one_div]
  exact h2.inv_tendsto_atTop

theorem G_ge_half {x : ℝ} (hx : 0 < x) : 1 / (2 * x) ≤ G x := by
  have hpart : ∀ n : ℕ, 1 / (2 * x) - 1 / (2 * (x + n) - 0) ≤ G x := by
    intro n
    have hs : 1 / (2 * x) - 1 / (2 * (x + n)) ≤ ∑ m ∈ Finset.range n, gstep (x + m) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have := gstep_ge (by positivity : 0 < x + n)
        push_cast
        rw [show x + ((n : ℝ) + 1) = x + n + 1 by ring]
        linarith
    rw [G_eq_sum hx n, sub_zero]
    linarith [G_nonneg (by positivity : 0 < x + n)]
  have hlim := (tendsto_const_nhds (x := 1 / (2 * x))).sub (tendsto_inv_two_add (x := x) 0)
  rw [sub_zero] at hlim
  exact le_of_tendsto' hlim hpart

theorem G_le_half {x : ℝ} (hx : 1 / 2 < x) : G x ≤ 1 / (2 * x - 1) := by
  have hx0 : 0 < x := by linarith
  refine le_of_tendsto' (hasSum_G hx0).tendsto_sum_nat fun n => ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hs : ∑ m ∈ Finset.range n, gstep (x + m) ≤ 1 / (2 * x - 1) - 1 / (2 * (x + n) - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := gstep_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)] : 1 / 2 < x + n)
      push_cast
      rw [show x + ((n : ℝ) + 1) = x + n + 1 by ring]
      linarith [ih (n.cast_nonneg)]
  have : 0 < 1 / (2 * (x + n) - 1) := div_pos one_pos (by linarith)
  linarith

theorem G_le_inv {x : ℝ} (hx : 0 < x) : G x ≤ 1 / x := by
  have h := log_sub_one_le_psi (by linarith : 1 < x + 1)
  rw [add_sub_cancel_right] at h
  have := psi_add_one hx
  unfold G; linarith

/-! ### The root near the reciprocal -/

theorem small_tail {d a : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 2 ^ 51) (ha : 0 < a) (hG : G a = d) :
    |a - 1 / (2 * d)| < 1 / (2 * d) / 2 ^ 50 := by
  set r := 1 / (2 * d)
  have hr : 0 < r := by positivity
  have hr50 : 2 ^ 50 ≤ r := by
    simp only [r]
    rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ 50 * (2 * d) ≤ 2 ^ 50 * (2 * (1 / 2 ^ 51)) := by gcongr
      _ = 1 := by norm_num
  have hlo : r ≤ a := by
    have := G_ge_half ha
    rw [hG, div_le_iff₀ (by positivity)] at this
    simp only [r]; rw [div_le_iff₀ (by positivity)]; linarith
  have hhi : a < r + 1 := by
    by_contra hc
    rw [not_lt] at hc
    have h1 := G_le_half (by linarith : 1 / 2 < r + 1)
    have h2 : 1 / (2 * (r + 1) - 1) < d := by
      rw [div_lt_iff₀ (by linarith)]
      simp only [r]; field_simp; nlinarith
    have h3 := G_strictAntiOn.antitoneOn (show r + 1 ∈ Ioi 0 from by simp; linarith)
      (show a ∈ Ioi 0 from ha) hc
    linarith
  rw [abs_of_nonneg (by linarith), lt_div_iff₀ (by positivity)]
  nlinarith

theorem log_bound {d : ℝ} (hd : 2 ^ 58 ≤ d) : log (2 * d) + 1 < d / 2 ^ 50 := by
  obtain ⟨t, hdt⟩ : ∃ t, d = 2 ^ 58 * t := ⟨d / 2 ^ 58, by field_simp⟩
  subst hdt
  have ht : 1 ≤ t := by
    by_contra h; rw [not_le] at h
    have : (2 : ℝ) ^ 58 * t < 2 ^ 58 * 1 := mul_lt_mul_of_pos_left h (by positivity)
    linarith
  have hlt : log t ≤ t - 1 := log_le_sub_one_of_pos (lt_of_lt_of_le one_pos ht)
  have e : log (2 * (2 ^ 58 * t)) = 59 * log 2 + log t := by
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity), log_pow]
    push_cast; ring
  have h2 : log 2 < 1 := by have := log_two_lt_d9; norm_num at this; linarith
  have h20 : 0 < log 2 := log_pos (by norm_num)
  have : (2 : ℝ) ^ 58 * t / 2 ^ 50 = 256 * t := by field_simp; norm_num
  rw [e, this]; nlinarith

theorem large_tail {d a : ℝ} (hd : 2 ^ 58 ≤ d) (ha : 0 < a) (hG : G a = d) :
    |a - 1 / d| < 1 / d / 2 ^ 50 := by
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hhi : a ≤ 1 / d := by
    have := G_le_inv ha
    rw [hG, le_div_iff₀ ha] at this
    rw [le_div_iff₀ hd0]; linarith
  have hlo : 1 / (2 * d) ≤ a := by
    have := G_ge_half ha
    rw [hG, div_le_iff₀ (by positivity)] at this
    rw [div_le_iff₀ (by positivity)]; linarith
  have ha1 : a ≤ 1 := hhi.trans (by rw [div_le_one hd0]; linarith)
  -- `1 / a = d - log a + psi (a + 1)`
  have hrec : 1 / a = d - log a + psi (a + 1) := by
    have := psi_add_one ha; unfold G at hG; linarith
  have hpsi : psi (a + 1) ≤ 1 := by
    have h1 := psi_le_log (by linarith : 0 < a + 1)
    have h2 := log_le_sub_one_of_pos (by linarith : 0 < a + 1)
    linarith
  have hlog : -log a ≤ log (2 * d) := by
    have := log_le_log (by positivity) hlo
    rw [one_div, log_inv] at this; linarith
  set c := log (2 * d) + 1
  -- `c < d / 2^50`, by `log t ≤ t - 1` with `t = d / 2^58`
  have hc : c < d / 2 ^ 50 := log_bound hd
  have hc0 : 0 < c := by
    have : 0 < log (2 * d) := log_pos (by linarith)
    simp only [c]; linarith
  have hinv : 1 / a ≤ d + c := by simp only [c]; linarith
  have ha' : 1 / (d + c) ≤ a := by
    rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ ha] at hinv; linarith
  rw [abs_of_nonpos (by linarith), neg_sub]
  calc 1 / d - a ≤ 1 / d - 1 / (d + c) := by linarith
    _ = c / (d * (d + c)) := by field_simp; ring
    _ < 1 / d / 2 ^ 50 := by
      rw [show 1 / d / 2 ^ 50 = 1 / (d * 2 ^ 50) by ring,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [lt_div_iff₀ (by positivity)] at hc
      nlinarith [mul_lt_mul_of_pos_left hc hd0]

/-! ### Midpoints are far from `2^t / M` -/

theorem sep_core {A : ℕ} (hA0 : 0 < A) (hA : ∀ w : ℕ, A ≠ 2 ^ w) (z : ℤ) :
    1 / (2 * (A : ℝ)) ≤ |A * (2 : ℝ) ^ z - 1| := by
  have hA3 : 3 ≤ A := by
    have h0 := hA 0; have h1 := hA 1; simp at h0 h1; omega
  have hAr : (3 : ℝ) ≤ A := by exact_mod_cast hA3
  have hhalf : 1 / (2 * (A : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨w, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · have : (1 : ℝ) ≤ 2 ^ (w : ℤ) := by rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
    have : (3 : ℝ) ≤ A * 2 ^ (w : ℤ) := by nlinarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [zpow_neg, zpow_natCast]
    have hW : (0 : ℝ) < 2 ^ w := by positivity
    rcases le_or_gt ((2 : ℝ) ^ w) (2 * A) with h | h
    · have h1 : (1 : ℝ) ≤ |(A : ℝ) - 2 ^ w| := by
        have hz : (A : ℤ) - 2 ^ w ≠ 0 := by
          intro e; apply hA w; exact_mod_cast (sub_eq_zero.mp e)
        have := Int.one_le_abs hz
        exact_mod_cast this
      have e : (A : ℝ) * (2 ^ w)⁻¹ - 1 = (A - 2 ^ w) / 2 ^ w := by field_simp
      rw [e, abs_div, abs_of_pos hW, le_div_iff₀ hW]
      calc 1 / (2 * (A : ℝ)) * 2 ^ w ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; exact h
        _ ≤ _ := h1
    · have : (A : ℝ) * (2 ^ w)⁻¹ < 1 / 2 := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hW]; linarith
      rw [abs_of_neg (by linarith)]
      linarith

/-- `N · 2^s` with `N > 1` odd is at least `r / (2 N M)` from `r = 2^t / M`: the ratio is
`N M · 2^(s - t)`, and `N M` is not a power of two. -/
theorem sep {N Mi : ℕ} (hN : Odd N) (hN1 : 1 < N) (hM : 0 < Mi) (s t : ℤ) :
    (2 : ℝ) ^ t / Mi / (2 * (N * Mi)) ≤ |N * (2 : ℝ) ^ s - 2 ^ t / Mi| := by
  have hA : ∀ w : ℕ, N * Mi ≠ 2 ^ w := by
    intro w h
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Dvd.intro Mi h)
    subst hi
    rcases i with _ | i
    · simp at hN1
    · exact (Nat.not_even_iff_odd.mpr hN) (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have core := sep_core (A := N * Mi) (Nat.mul_pos (by omega) hM) hA (s - t)
  have hMr : (0 : ℝ) < Mi := by exact_mod_cast hM
  have e : N * (2 : ℝ) ^ s - 2 ^ t / Mi =
      2 ^ t / Mi * (((N * Mi : ℕ) : ℝ) * 2 ^ (s - t) - 1) := by
    rw [zpow_sub₀ two_ne_zero]; push_cast; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc (2 : ℝ) ^ t / Mi / (2 * (N * Mi)) = 2 ^ t / Mi * (1 / (2 * ((N * Mi : ℕ) : ℝ))) := by
        push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left core (by positivity)

theorem sig_pos (f : Format) {j : ℕ} (hj : 0 < j) : 0 < f.sig j := by
  have hP := f.P_pos
  unfold Format.sig
  split_ifs with h
  · unfold Format.E at h; unfold Format.M
    have : j < f.P := by
      by_contra hc; rw [not_lt] at hc
      have := Nat.div_pos hc hP; omega
    rw [Nat.mod_eq_of_lt this]; omega
  · omega

/-- Every binary32 midpoint above the first is more than `r / 2^50` from `r = 2^t / M`
when `M < 2^24`. -/
theorem mid_far {Mi : ℕ} {t : ℤ} (hM0 : 0 < Mi) (hM : Mi < 2 ^ 24) {j : ℕ} (hj : 0 < j) :
    (2 : ℝ) ^ t / Mi / 2 ^ 50 < |binary32.mid j - 2 ^ t / Mi| := by
  have hN := binary32.mid_bits j
  have hp : binary32.p + 1 = 25 := rfl
  rw [hp] at hN
  have hs := sig_pos binary32 hj
  have key := sep (N := 2 * binary32.sig j + 1) (Mi := Mi) (odd_two_mul_add_one _)
    (by omega) hM0 (binary32.expo j - 1) t
  rw [binary32.decode_mid j]
  push_cast at key
  refine lt_of_lt_of_le ?_ key
  have hNr : ((2 * binary32.sig j + 1 : ℕ) : ℝ) < 2 ^ 25 := by exact_mod_cast hN
  have hMr : (Mi : ℝ) < 2 ^ 24 := by exact_mod_cast hM
  have hMr0 : (0 : ℝ) < Mi := by exact_mod_cast hM0
  push_cast at hNr
  have hprod : (2 * (binary32.sig j : ℝ) + 1) * Mi < 2 ^ 49 := by
    calc _ < (2 : ℝ) ^ 25 * 2 ^ 24 := mul_lt_mul'' hNr hMr (by positivity) (by positivity)
      _ = 2 ^ 49 := by norm_num
  have hr : (0 : ℝ) < 2 ^ t / Mi := by positivity
  exact div_lt_div_of_pos_left hr (by positivity) (by linarith)

/-! ### Same cell, same rounding -/

theorem rne_congr (f : Format) {x y : ℝ}
    (h : ∀ j < f.inf, (f.mid j < x ↔ f.mid j < y) ∧ f.mid j ≠ x ∧ f.mid j ≠ y) (k : ℕ) :
    f.IsRNE x k ↔ f.IsRNE y k := by
  have key : ∀ {x y : ℝ}, (∀ j < f.inf, (f.mid j < x ↔ f.mid j < y) ∧ f.mid j ≠ x ∧
      f.mid j ≠ y) → f.IsRNE x k → f.IsRNE y k := by
    intro x y h ⟨hk, hlo, hhi⟩
    refine ⟨hk, ?_, ?_⟩
    · by_cases h0 : k = 0
      · exact Or.inl h0
      rcases hlo with h0' | hlt | ⟨heq, _⟩
      · exact absurd h0' h0
      · exact Or.inr (Or.inl ((h (k - 1) (by omega)).1.mp hlt))
      · exact absurd heq.symm (h (k - 1) (by omega)).2.1
    · by_cases h0 : k = f.inf
      · exact Or.inl h0
      obtain ⟨hiff, hx, hy⟩ := h k (by omega)
      rcases hhi with h0' | hlt | ⟨heq, _⟩
      · exact absurd h0' h0
      · refine Or.inr (Or.inl ?_)
        rcases lt_or_gt_of_ne hy with h1 | h1
        · exact absurd (hiff.mpr h1) (not_lt.mpr hlt.le)
        · exact h1
      · exact absurd heq.symm hx
  exact ⟨key h, key fun j hj => ⟨(h j hj).1.symm, (h j hj).2.2, (h j hj).2.1⟩⟩

theorem same_cell (f : Format) {a r : ℝ} (h0a : f.mid 0 < a) (h0r : f.mid 0 < r)
    (hfar : ∀ j, 0 < j → |a - r| < |f.mid j - r|) (k : ℕ) : f.IsRNE a k ↔ f.IsRNE r k := by
  refine rne_congr f (fun j _ => ?_) k
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨⟨fun _ => h0r, fun _ => h0a⟩, h0a.ne, h0r.ne⟩
  · have hf := hfar j hj
    have h1 := le_abs_self (a - r)
    have h2 := neg_abs_le (a - r)
    rcases lt_trichotomy (f.mid j) r with hm | hm | hm
    · rw [abs_of_neg (by linarith : f.mid j - r < 0)] at hf
      exact ⟨⟨fun _ => hm, fun _ => by linarith⟩, by intro e; linarith, hm.ne⟩
    · rw [hm, sub_self, abs_zero] at hf; exact absurd hf (not_lt.mpr (abs_nonneg _))
    · rw [abs_of_pos (by linarith : 0 < f.mid j - r)] at hf
      exact ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, by intro e; linarith, hm.ne'⟩

/-! ### The binary32 tails -/

open Format in
theorem val_small : binary32.val (76 * 2 ^ 23) = 1 / 2 ^ 51 := by
  rw [decode_val]; norm_num [sig, expo, E, M, P, binary32]

open Format in
theorem val_large : binary32.val (185 * 2 ^ 23) = 2 ^ 58 := by
  rw [decode_val]; norm_num [sig, expo, E, M, P, binary32]

open Format in
theorem mid_zero : binary32.mid 0 = 1 / 2 ^ 150 := by
  rw [decode_mid]; norm_num [sig, expo, E, M, P, binary32]

open Format in
theorem val_inf32 : binary32.val binary32.inf = 2 ^ 128 := by
  rw [val_inf]; norm_num [binary32]

open Format in
theorem sig_lt32 (i : ℕ) : binary32.sig i < 2 ^ 24 := by
  have h := binary32.sig_lt i
  have hP : binary32.P = 2 ^ 23 := by norm_num [P, binary32]
  rw [hP] at h; omega

set_option maxRecDepth 4000 in
/-- Small statistics: for `0 < d ≤ 2^-51` the binary32 shape is the binary32 rounding of
`1 / (2 d)`. -/
theorem shape_small {i : ℕ} (hi0 : 0 < i) (hi : i ≤ 76 * 2 ^ 23) {a : ℝ} (ha : 0 < a)
    (hG : G a = binary32.val i) (k : ℕ) :
    binary32.IsRNE a k ↔ binary32.IsRNE (1 / (2 * binary32.val i)) k := by
  have hd0 : 0 < binary32.val i := by
    have := binary32.val_strictMono hi0; rwa [binary32.val_zero] at this
  have hd : binary32.val i ≤ 1 / 2 ^ 51 := by
    rw [← val_small]; exact binary32.val_strictMono.monotone hi
  have htail := small_tail hd0 hd ha hG
  have hr : 1 / (2 * binary32.val i) =
      (2 : ℝ) ^ (-binary32.expo i - 1) / binary32.sig i := by
    rw [binary32.decode_val, zpow_sub₀ two_ne_zero, zpow_neg, zpow_one]
    have : (0 : ℝ) < binary32.sig i := by exact_mod_cast sig_pos _ hi0
    field_simp
  have hr50 : 2 ^ 50 ≤ 1 / (2 * binary32.val i) := by
    rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ 50 * (2 * binary32.val i) ≤ 2 ^ 50 * (2 * (1 / 2 ^ 51)) := by gcongr
      _ = 1 := by norm_num
  have hlo := (abs_sub_lt_iff.mp htail).2
  refine same_cell _ ?_ ?_ (fun j hj => ?_) k
  · rw [mid_zero]
    have : (1 : ℝ) / 2 ^ 150 < 1 := by norm_num
    have : 1 / (2 * binary32.val i) / 2 ^ 50 ≤ 1 / (2 * binary32.val i) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    linarith
  · rw [mid_zero]
    have : (1 : ℝ) / 2 ^ 150 < 1 := by norm_num
    have : (1 : ℝ) ≤ 2 ^ 50 := one_le_pow₀ (by norm_num)
    linarith
  · rw [hr] at htail ⊢
    exact htail.trans (mid_far (sig_pos _ hi0) (sig_lt32 i) hj)

set_option maxRecDepth 4000 in
/-- Large statistics: for `d ≥ 2^58` the binary32 shape is the binary32 rounding of
`1 / d`. -/
theorem shape_large {i : ℕ} (hi : 185 * 2 ^ 23 ≤ i) (hinf : i < binary32.inf) {a : ℝ}
    (ha : 0 < a) (hG : G a = binary32.val i) (k : ℕ) :
    binary32.IsRNE a k ↔ binary32.IsRNE (1 / binary32.val i) k := by
  have hd : 2 ^ 58 ≤ binary32.val i := by
    rw [← val_large]; exact binary32.val_strictMono.monotone hi
  have hd0 : 0 < binary32.val i := lt_of_lt_of_le (by positivity) hd
  have hd128 : binary32.val i < 2 ^ 128 := by
    rw [← val_inf32]; exact binary32.val_strictMono hinf
  have hi0 : 0 < i := lt_of_lt_of_le (by norm_num) hi
  have htail := large_tail hd ha hG
  have hr : 1 / binary32.val i =
      (2 : ℝ) ^ (-binary32.expo i) / binary32.sig i := by
    rw [binary32.decode_val, zpow_neg]
    have : (0 : ℝ) < binary32.sig i := by exact_mod_cast sig_pos _ hi0
    field_simp
  have hrlo : 1 / 2 ^ 128 < 1 / binary32.val i :=
    one_div_lt_one_div_of_lt hd0 hd128
  have hlo := (abs_sub_lt_iff.mp htail).2
  have h150 : (1 : ℝ) / 2 ^ 150 < 1 / 2 ^ 128 / 2 := by norm_num
  refine same_cell _ ?_ ?_ (fun j hj => ?_) k
  · rw [mid_zero]
    have : 1 / binary32.val i / 2 ^ 50 ≤ 1 / binary32.val i / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    linarith
  · rw [mid_zero]; linarith
  · rw [hr] at htail ⊢
    exact htail.trans (mid_far (sig_pos _ hi0) (sig_lt32 i) hj)

/-- The two tails hold 1,224,736,768 of the 2,139,095,039 positive finite inputs. -/
theorem tail_words : (Finset.Icc 1 (76 * 2 ^ 23)).card +
    (Finset.Ico (185 * 2 ^ 23) binary32.inf).card = 1224736768 := by
  rw [Nat.card_Icc, Nat.card_Ico]
  norm_num [Format.inf, Format.P, binary32]

end CrMle.Tails
