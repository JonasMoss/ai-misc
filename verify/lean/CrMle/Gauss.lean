import CrMle.Digamma

/-!
# Gauss's digamma theorem

For integers `1 ≤ p < q` (DLMF 5.4.19, with `½ log(2 - 2 cos 2x) = log(2 sin x)`),

  `ψ(p/q) = -γ - log q - (π/2) cot(πp/q) + ∑_{k=1}^{q-1} cos(2πkp/q) log(2 sin(πk/q))`.

* `tendsto_log_series`: `∑ z^m/m → -log(1 - z)` on the unit circle away from `1`, by
  Dirichlet's test and Abel's limit theorem.
* `filter_sum`: the root-of-unity filter `q ∑_{n<N} 1/(qn+p) = ∑_k ζ^(k(q-p)) S_k(qN)`.
* `gauss_complex`: for `1 ≤ p ≤ q` and `ζ = exp(2πi/q)`,
  `ψ(p/q) = -γ - log q + ∑_{k=1}^{q-1} ζ^(k(q-p)) log(1 - ζ^k)`, from
  `ψ(x) = lim (log(x+N) - ∑_{n<N} 1/(x+n))`.
* `gauss`: the real form, taking real parts. The `π` part is `trig_sum`, from
  `∑_k k w^k = q/(w - 1)` and `1 - e^(2it) = 2 sin t · e^(i(t - π/2))`.
-/

open Real Filter Topology Finset

namespace CrMle.Gauss

/-! ### The logarithm series on the unit circle -/

theorem re_lt_one {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : z.re < 1 := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this; nlinarith
  by_contra! h
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
  have hre : z.re = 1 := by nlinarith
  exact h1 (Complex.ext (by simp [hre]) (by simp [him]))

theorem one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    1 - z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; exact re_lt_one hz h1))

theorem geom_bound {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (n : ℕ) :
    ‖∑ m ∈ range n, z ^ (m + 1)‖ ≤ 2 / ‖z - 1‖ := by
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have e : ∑ m ∈ range n, z ^ (m + 1) = z * ((z ^ n - 1) / (z - 1)) := by
    rw [← geom_sum_eq h1, mul_sum]; congr 1; ext m; ring
  rw [e, norm_mul, hz, one_mul, norm_div]
  gcongr
  calc ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz]; norm_num

/-- `∑ z^(m+1)/(m+1)` converges on the unit circle away from `1` (Dirichlet). -/
theorem log_series_cauchy {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    CauchySeq fun M => ∑ m ∈ range M, z ^ (m + 1) / (m + 1) := by
  have hanti : Antitone fun m : ℕ => 1 / ((m : ℝ) + 1) := fun a b hab => by
    apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hab 1
  have := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    tendsto_one_div_add_atTop_nhds_zero_nat (geom_bound hz h1)
  have e : (fun M => ∑ m ∈ range M, z ^ (m + 1) / (m + 1)) =
      fun M => ∑ m ∈ range M, (1 / ((m : ℝ) + 1)) • z ^ (m + 1) := by
    funext M; refine sum_congr rfl fun m _ => ?_
    rw [Complex.real_smul]; push_cast; ring
  rw [e]; exact this

/-- `∑ z^(m+1)/(m+1) → -log(1 - z)` on the unit circle away from `1` (Abel). -/
theorem tendsto_log_series {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    Tendsto (fun M => ∑ m ∈ range M, z ^ (m + 1) / (m + 1)) atTop
      (𝓝 (-Complex.log (1 - z))) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (log_series_cauchy hz h1)
  have hg : Tendsto (fun N => ∑ n ∈ range N, z ^ n / n) atTop (𝓝 l) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine hl.congr fun N => ?_
    rw [sum_range_succ']; push_cast; simp
  have habel := Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hg
  have h2 : Tendsto (fun w : ℂ => ∑' n : ℕ, z ^ n / (n : ℂ) * w ^ n)
      ((𝓝[<] (1 : ℝ)).map Complex.ofReal) (𝓝 (-Complex.log (1 - z))) := by
    rw [tendsto_map'_iff]
    have hc : ContinuousAt (fun w : ℂ => -Complex.log (1 - z * w)) 1 :=
      ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).clog
        (by simpa using one_sub_mem_slitPlane hz h1)).neg
    have hr : Tendsto Complex.ofReal (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have := hc.tendsto.comp hr
    simp only [mul_one] at this
    refine this.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx' : ‖z * x‖ < 1 := by
      rw [norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
    simp only [Function.comp]
    rw [← (Complex.hasSum_taylorSeries_neg_log hx').tsum_eq]
    congr 1; ext n; rw [mul_pow]; ring
  rwa [tendsto_nhds_unique habel h2] at hl

/-! ### The root-of-unity filter -/

/-- The primitive `q`-th root of unity `exp(2πi/q)`. -/
noncomputable def zeta (q : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / q)

theorem zeta_prim {q : ℕ} (hq : 0 < q) : IsPrimitiveRoot (zeta q) q :=
  Complex.isPrimitiveRoot_exp q hq.ne'

theorem root_sum {q : ℕ} (hq : 0 < q) (j : ℕ) :
    ∑ k ∈ range q, (zeta q ^ j) ^ k = if q ∣ j then (q : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := h
    simp [pow_mul, (zeta_prim hq).pow_eq_one]
  · have hne : zeta q ^ j ≠ 1 := fun h' => h (((zeta_prim hq).pow_eq_one_iff_dvd j).mp h')
    have : (zeta q ^ j) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (zeta_prim hq).pow_eq_one, one_pow]
    rw [geom_sum_eq hne, this, sub_self, zero_div]

/-- The partial sums `S_k(M) = ∑_{m<M} ζ^(k(m+1))/(m+1)`. -/
noncomputable def S (q k M : ℕ) : ℂ := ∑ m ∈ range M, (zeta q ^ k) ^ (m + 1) / (m + 1)

theorem dvd_iff_eq {q i r : ℕ} (hi : i < q) (hr : r < q) : q ∣ i + 1 + r ↔ i + 1 + r = q := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · simp at hc
    · simpa using hc
    · nlinarith
  · intro h; rw [h]

theorem swap_sum {q : ℕ} (hq : 0 < q) (r M : ℕ) :
    ∑ k ∈ range q, zeta q ^ (k * r) * S q k M =
      ∑ m ∈ range M, (if q ∣ m + 1 + r then (q : ℂ) else 0) / (m + 1) := by
  simp only [S, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← root_sum hq, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [← pow_mul, ← pow_mul, show (m + 1 + r) * k = k * r + k * (m + 1) by ring, pow_add]
  ring

/-- The filter: `q ∑_{n<N} 1/(qn+p) = ∑_k ζ^(k(q-p)) S_k(qN)` for `1 ≤ p ≤ q`. -/
theorem filter_sum {q p : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (N : ℕ) :
    ∑ k ∈ range q, zeta q ^ (k * (q - p)) * S q k (q * N) =
      q * ∑ n ∈ range N, (1 : ℂ) / (q * n + p) := by
  have hq : 0 < q := by omega
  rw [swap_sum hq]
  set r := q - p with hr
  have hrq : r < q := by omega
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show q * (N + 1) = q * N + q by ring, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have hblock : ∀ i ∈ range q, (if q ∣ q * N + i + 1 + r then (q : ℂ) else 0) /
        ((q * N + i : ℕ) + 1) = if i = p - 1 then (q : ℂ) / (q * N + p) else 0 := by
      intro i hi
      have hi' := mem_range.mp hi
      have hd : q ∣ q * N + i + 1 + r ↔ i = p - 1 := by
        rw [show q * N + i + 1 + r = q * N + (i + 1 + r) by ring,
          Nat.dvd_add_right (dvd_mul_right q N), dvd_iff_eq hi' hrq]
        omega
      split_ifs with c1 c2 c2
      · congr 1; subst c2; push_cast [Nat.cast_sub hp]; ring
      · exact absurd (hd.mp c1) c2
      · exact absurd (hd.mpr c2) c1
      · exact zero_div _
    rw [sum_congr rfl hblock, sum_ite_eq' (range q) (p - 1)]
    split_ifs with h
    · ring
    · exact absurd (mem_range.mpr (by omega)) h

/-! ### Assembly -/

theorem S_zero (q M : ℕ) : S q 0 M = ((harmonic M : ℝ) : ℂ) := by
  simp only [S, pow_zero, one_pow, harmonic]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  rw [one_div]

theorem rat_sum {p q : ℕ} (hp : 1 ≤ p) (hq : 0 < q) (N : ℕ) :
    ∑ k ∈ range N, 1 / ((p : ℝ) / q + k) = q * ∑ n ∈ range N, 1 / ((q : ℝ) * n + p) := by
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have : (0 : ℝ) < q * n + p := by positivity
  field_simp
  ring

/-- Gauss's digamma theorem, complex form: for `1 ≤ p ≤ q`,
`ψ(p/q) = -γ - log q + ∑_{k=1}^{q-1} ζ^(k(q-p)) log(1 - ζ^k)`. -/
theorem gauss_complex {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ((psi (p / q) : ℝ) : ℂ) = -(eulerMascheroniConstant : ℂ) - (Real.log q : ℂ) +
      ∑ k ∈ Ico 1 q, zeta q ^ (k * (q - p)) * Complex.log (1 - zeta q ^ k) := by
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : (0 : ℝ) < p / q := div_pos (by exact_mod_cast hp) hqR
  have hpsi := (Complex.continuous_ofReal.tendsto _).comp (tendsto_psi hx)
  have hqN : Tendsto (fun N : ℕ => q * N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hq) tendsto_id
  have L1 : Tendsto (fun N : ℕ => ((Real.log ((p : ℝ) / q + N) - Real.log N : ℝ) : ℂ)) atTop
      (𝓝 ((0 : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    refine ((tendsto_log_comp_add_sub_log ((p : ℝ) / q)).comp
      tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp [add_comm]
  have L2 : Tendsto (fun N : ℕ => (((harmonic (q * N) : ℝ) - Real.log ((q * N : ℕ) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 (eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_harmonic_sub_log.comp hqN)
  have L3 : ∀ k ∈ Ico 1 q, Tendsto (fun N : ℕ => zeta q ^ (k * (q - p)) * S q k (q * N)) atTop
      (𝓝 (zeta q ^ (k * (q - p)) * -Complex.log (1 - zeta q ^ k))) := by
    intro k hk
    obtain ⟨hk1, hkq⟩ := mem_Ico.mp hk
    have hz : ‖zeta q ^ k‖ = 1 := by rw [norm_pow, (zeta_prim hq).norm'_eq_one hq.ne', one_pow]
    have h1 : zeta q ^ k ≠ 1 := (zeta_prim hq).pow_ne_one_of_pos_of_lt (by omega) hkq
    exact ((tendsto_log_series hz h1).comp hqN).const_mul _
  have hlim := ((L1.sub (tendsto_const_nhds (x := ((Real.log q : ℝ) : ℂ)))).sub L2).sub
    (tendsto_finsetSum _ L3)
  have key := tendsto_nhds_unique hpsi (hlim.congr' ?_)
  · rw [key]; simp only [Complex.ofReal_zero, zero_sub, mul_neg, sum_neg_distrib]; ring
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hfil := filter_sum hp hpq N
  rw [sum_range_eq_add_Ico _ hq] at hfil
  simp only [zero_mul, pow_zero, one_mul, S_zero] at hfil
  have hlog : Real.log ((q : ℝ) * N) = Real.log q + Real.log N := Real.log_mul hqR.ne' hN'.ne'
  simp only [Function.comp, rat_sum hp hq]
  push_cast
  rw [← hfil, hlog]
  push_cast
  ring

/-! ### The real form -/

theorem zeta_pow (q n : ℕ) : zeta q ^ n = Complex.exp (↑(2 * π * n / q) * Complex.I) := by
  rw [zeta, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

/-- `1 - e^(2it) = 2 sin t · e^(i(t - π/2))`. -/
theorem one_sub_exp (t : ℝ) :
    1 - Complex.exp (↑(2 * t) * Complex.I) =
      ((2 * sin t : ℝ) : ℂ) * Complex.exp (↑(t - π / 2) * Complex.I) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_sub_pi_div_two, sin_sub_pi_div_two,
    cos_two_mul, sin_two_mul]
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> nlinarith [sin_sq_add_cos_sq t]

/-- `log(1 - e^(2it)) = log(2 sin t) + i(t - π/2)` for `0 < t < π`. -/
theorem log_one_sub_exp {t : ℝ} (h0 : 0 < t) (hπ : t < π) :
    Complex.log (1 - Complex.exp (↑(2 * t) * Complex.I)) =
      ↑(Real.log (2 * sin t)) + ↑(t - π / 2) * Complex.I := by
  have hs : 0 < 2 * sin t := by have := sin_pos_of_pos_of_lt_pi h0 hπ; linarith
  rw [one_sub_exp, show ((2 * sin t : ℝ) : ℂ) = Complex.exp ↑(Real.log (2 * sin t)) by
    rw [← Complex.ofReal_exp, Real.exp_log hs], ← Complex.exp_add, Complex.log_exp]
  · simp; linarith [pi_pos]
  · simp; linarith [pi_pos]

/-- `(∑_{k<n} k w^k)(w - 1) = (n - 1) w^n - ∑_{k<n} w^k + 1`. -/
theorem weighted_geom (w : ℂ) (n : ℕ) :
    (∑ k ∈ range n, (k : ℂ) * w ^ k) * (w - 1) = (n - 1) * w ^ n - ∑ k ∈ range n, w ^ k + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, add_mul, ih]; push_cast; ring

/-- `Im (q/(e^(2it) - 1)) = -(q/2) cot t` for `0 < t < π`. -/
theorem im_div {t : ℝ} (h0 : 0 < t) (hπ : t < π) (c : ℝ) :
    ((c : ℂ) / (Complex.exp (↑(2 * t) * Complex.I) - 1)).im = -(c / 2) * cot t := by
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi h0 hπ
  have e : (c : ℂ) / (Complex.exp (↑(2 * t) * Complex.I) - 1) =
      ((-c / (2 * sin t) : ℝ) : ℂ) * Complex.exp (↑(π / 2 - t) * Complex.I) := by
    rw [show Complex.exp (↑(2 * t) * Complex.I) - 1 =
      -(1 - Complex.exp (↑(2 * t) * Complex.I)) by ring, one_sub_exp]
    have hne : ((2 * sin t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * sin t ≠ 0)
    rw [div_eq_iff (neg_ne_zero.mpr (mul_ne_zero hne (Complex.exp_ne_zero _)))]
    have h1 : Complex.exp (↑(π / 2 - t) * Complex.I) * Complex.exp (↑(t - π / 2) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]; simp
    calc (c : ℂ) = ((-c / (2 * sin t) : ℝ) : ℂ) * -((2 * sin t : ℝ) : ℂ) *
          (Complex.exp (↑(π / 2 - t) * Complex.I) * Complex.exp (↑(t - π / 2) * Complex.I)) := by
          have hr : (-c / (2 * sin t)) * -(2 * sin t) = c := by field_simp
          rw [h1, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_mul, hr]
      _ = _ := by ring
  rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sin_pi_div_two_sub]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [cot_eq_cos_div_sin]; field_simp; ring

/-- The `π` part: `∑_{k=1}^{q-1} sin(2πkp/q) (πk/q - π/2) = -(π/2) cot(πp/q)` for `1 ≤ p < q`. -/
theorem trig_sum {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    ∑ k ∈ Ico 1 q, sin (2 * π * k * p / q) * (π * k / q - π / 2) = -(π / 2) * cot (π * p / q) := by
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set w := zeta q ^ p
  have hw1 : w ≠ 1 := (zeta_prim hq).pow_ne_one_of_pos_of_lt (by omega) hpq
  have hwq : w ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, (zeta_prim hq).pow_eq_one, one_pow]
  have hgs : ∑ k ∈ range q, w ^ k = 0 := by
    have := root_sum hq p
    simp only [Nat.not_dvd_of_pos_of_lt (by omega) hpq, ↓reduceIte] at this
    exact this
  have hkw : ∑ k ∈ range q, (k : ℂ) * w ^ k = (q : ℂ) / (w - 1) := by
    rw [eq_div_iff (sub_ne_zero.mpr hw1), weighted_geom, hwq, hgs]; ring
  have hwk : ∀ k : ℕ, (w ^ k).im = sin (2 * π * k * p / q) := by
    intro k
    rw [← pow_mul, zeta_pow, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    congr 1; push_cast; ring
  have ht0 : 0 < π * p / q := by have : (0 : ℝ) < p := by exact_mod_cast hp
                                 positivity
  have htπ : π * p / q < π := by
    rw [div_lt_iff₀ hqR]; have : (p : ℝ) < q := by exact_mod_cast hpq
    nlinarith [pi_pos]
  have h1 := congrArg Complex.im hgs
  rw [Complex.im_sum, Complex.zero_im] at h1
  simp only [hwk] at h1
  have h2 := congrArg Complex.im hkw
  rw [Complex.im_sum] at h2
  simp only [show ∀ k : ℕ, ((k : ℂ) * w ^ k).im = k * sin (2 * π * k * p / q) from fun k => by
    rw [show (k : ℂ) = ((k : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, hwk]] at h2
  rw [show w = Complex.exp (↑(2 * (π * p / q)) * Complex.I) by
      simp only [w, zeta_pow]; congr 3; ring,
    show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, im_div ht0 htπ] at h2
  rw [sum_range_eq_add_Ico _ hq] at h1 h2
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, sin_zero, zero_add] at h1 h2
  have e : ∑ k ∈ Ico 1 q, sin (2 * π * k * p / q) * (π * k / q - π / 2) =
      π / q * ∑ k ∈ Ico 1 q, (k : ℝ) * sin (2 * π * k * p / q) -
        π / 2 * ∑ k ∈ Ico 1 q, sin (2 * π * k * p / q) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e, h1, h2]; field_simp; ring

/-- **Gauss's digamma theorem**: for `1 ≤ p < q`,
`ψ(p/q) = -γ - log q - (π/2) cot(πp/q) + ∑_{k=1}^{q-1} cos(2πkp/q) log(2 sin(πk/q))`. -/
theorem gauss {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    psi (p / q) = -eulerMascheroniConstant - Real.log q - π / 2 * cot (π * p / q) +
      ∑ k ∈ Ico 1 q, cos (2 * π * k * p / q) * Real.log (2 * sin (π * k / q)) := by
  have hq : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h := congrArg Complex.re (gauss_complex hp hpq.le)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.re_sum] at h
  rw [h]
  have hterm : ∀ k ∈ Ico 1 q, (zeta q ^ (k * (q - p)) * Complex.log (1 - zeta q ^ k)).re =
      cos (2 * π * k * p / q) * Real.log (2 * sin (π * k / q)) +
        sin (2 * π * k * p / q) * (π * k / q - π / 2) := by
    intro k hk
    obtain ⟨hk1, hkq⟩ := mem_Ico.mp hk
    have ht0 : 0 < π * k / q := by have : (0 : ℝ) < k := by exact_mod_cast hk1
                                   positivity
    have htπ : π * k / q < π := by
      rw [div_lt_iff₀ hqR]; have : (k : ℝ) < q := by exact_mod_cast hkq
      nlinarith [pi_pos]
    have hang : 2 * π * ((k * (q - p) : ℕ) : ℝ) / q = k * (2 * π) - 2 * π * k * p / q := by
      push_cast [Nat.cast_sub hpq.le]; field_simp
    rw [zeta_pow, zeta_pow, show 2 * π * (k : ℝ) / q = 2 * (π * k / q) by ring,
      log_one_sub_exp ht0 htπ, hang, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, cos_nat_mul_two_pi_sub, sin_nat_mul_two_pi_sub]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, trig_sum hp hpq]
  ring

end CrMle.Gauss
