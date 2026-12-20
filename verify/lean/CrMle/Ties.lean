import CrMle.GammaModel
import CrMle.BetaModel
import Mathlib.NumberTheory.Harmonic.Int

/-!
# Exact ties: what follows from the arithmetic lemma

ROUNDING.md derives the tie results from an arithmetic lemma (M7): for distinct positive
rationals `r, s`, `exp (ψ r - ψ s)` is algebraic only if `{r, s} = {1/2, 1}`. Its proof
needs Gauss's digamma theorem at rationals (proved in `CrMle.Gauss`) and Baker's theorems.
Here M7 enters as the explicit premise `DigammaLemma`; `CrMle.Baker.digammaLemma` derives it
from Baker's theorem. What is proved:

* `psi_one_sub_half`: `ψ 1 - ψ (1/2) = 2 log 2`, so the exceptional pair is algebraic
  (`digammaLemma_sharp`). This is the converse direction of M7.
* `harmonic_eq_odd`: `H_m = 2 Σ_{j<n} 1/(2j+1)` forces `m = n = 0`, the arithmetic step that
  finishes M7 once Gauss's formula and Baker have reduced it to rational parts.
* `gamma_rational_pair`, `gamma_rational_shapes` (M8): rational samples have at most one
  rational shape, unless all rational shapes lie in `{1/2, 1}`.
* `beta_not_both_rational` (M10): for dyadic samples in `(0, 1)` the two Beta shapes are
  not both rational.
* `beta_no_tie` (M11): under hypothesis B, no Beta shape equals a rounding boundary.

Hypothesis G (M9) concerns Euler's constant through Gauss's formula and is not stated here.
The termination argument (M12) is not formalized.
-/

open Real Set Filter Topology Finset

namespace CrMle.Ties

/-! ### The exceptional pair -/

theorem psi_one_sub_half : psi 1 - psi (1 / 2) = 2 * log 2 := by
  set f1 : ℝ → ℝ := fun s => log (Gamma s) + log (Gamma (s + 1 / 2))
  set f2 : ℝ → ℝ := fun s => log (Gamma (2 * s)) + (1 - 2 * s) * log 2 + log (√π)
  have heq : f1 =ᶠ[𝓝 (1 / 2)] f2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hs : (0 : ℝ) < s := hs
    have g1 := Gamma_pos_of_pos hs
    have g2 := Gamma_pos_of_pos (by linarith : 0 < s + 1 / 2)
    have g3 := Gamma_pos_of_pos (by linarith : 0 < 2 * s)
    have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
    simp only [f1, f2]
    rw [← log_mul g1.ne' g2.ne', Real.Gamma_mul_Gamma_add_half,
      log_mul (by positivity) hpi.ne', log_mul g3.ne' (by positivity), log_rpow two_pos]
  have h1 : HasDerivAt f1 (psi (1 / 2) + psi 1) (1 / 2) := by
    have a := logGamma_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 2)
    have b := (logGamma_hasDerivAt (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2)).comp_add_const
      (1 / 2) (1 / 2)
    rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at b
    exact a.add b
  have h2 : HasDerivAt f2 (psi 1 * 2 + -(2 * log 2)) (1 / 2) := by
    have a := (logGamma_hasDerivAt (by norm_num : (0 : ℝ) < 2 * (1 / 2))).comp (1 / 2)
      ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, mul_one] at a
    have c := (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 1).mul_const (log 2)
    have h := (a.add c).add_const (log (√π))
    rw [show psi 1 * 2 + -(2 * log 2) = psi 1 * 2 + -(2 * 1) * log 2 by ring]
    exact h
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  linarith

theorem exp_psi_one_half : exp (psi 1 - psi (1 / 2)) = 4 := by
  rw [psi_one_sub_half, show (2 : ℝ) * log 2 = log 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring, exp_log (by norm_num)]

/-- The converse of M7: the pair `{1/2, 1}` does give algebraic values. -/
theorem digammaLemma_sharp :
    IsAlgebraic ℚ (exp (psi 1 - psi (1 / 2))) ∧ IsAlgebraic ℚ (exp (psi (1 / 2) - psi 1)) := by
  have h4 : IsAlgebraic ℚ (exp (psi 1 - psi (1 / 2))) := by
    rw [exp_psi_one_half]; exact_mod_cast isAlgebraic_ratCast ℚ (4 : ℚ)
  refine ⟨h4, ?_⟩
  rw [show psi (1 / 2) - psi 1 = -(psi 1 - psi (1 / 2)) by ring, exp_neg]
  exact h4.inv

/-! ### The harmonic step -/

theorem val_odd_sum (n : ℕ) : (∑ j ∈ range n, (1 : ℚ) / (2 * j + 1)) = 0 ∨
    0 ≤ padicValRat 2 (∑ j ∈ range n, (1 : ℚ) / (2 * j + 1)) := by
  induction n with
  | zero => left; simp
  | succ n ih =>
    rw [sum_range_succ]
    have ht : padicValRat 2 ((1 : ℚ) / (2 * n + 1)) = 0 := by
      have e : (1 : ℚ) / (2 * n + 1) = ((2 * n + 1 : ℕ) : ℚ)⁻¹ := by push_cast; ring
      rw [e, padicValRat.inv, padicValRat.of_nat]
      simp only [neg_eq_zero, Nat.cast_eq_zero]
      exact multiplicity_eq_zero_of_not_dvd (by omega)
    have hpos : 0 < (1 : ℚ) / (2 * n + 1) := by positivity
    have hS : 0 ≤ ∑ j ∈ range n, (1 : ℚ) / (2 * j + 1) := sum_nonneg fun j _ => by positivity
    right
    rcases ih with h | h
    · rw [h, zero_add, ht]
    · have hne : ∑ j ∈ range n, (1 : ℚ) / (2 * j + 1) + 1 / (2 * n + 1) ≠ 0 := by
        linarith
      have := padicValRat.min_le_padicValRat_add (p := 2) hne
      rw [ht] at this
      exact le_trans (le_min h le_rfl) this

theorem one_le_harmonic {m : ℕ} (hm : 0 < m) : 1 ≤ harmonic m := by
  have := single_le_sum (f := fun i : ℕ => ((↑(i + 1) : ℚ))⁻¹) (fun i _ => by positivity)
    (mem_range.mpr hm)
  simpa [harmonic] using this

/-- `H_m = 2 Σ_{j<n} 1/(2j+1)` only for `m = n = 0`: for `m ≥ 2` the left side has
negative 2-adic valuation and the right side positive. -/
theorem harmonic_eq_odd {m n : ℕ} (h : harmonic m = 2 * ∑ j ∈ range n, (1 : ℚ) / (2 * j + 1)) :
    m = 0 ∧ n = 0 := by
  set S := ∑ j ∈ range n, (1 : ℚ) / (2 * j + 1)
  have hS1 : 0 < n → 1 ≤ S := fun hn => by
    have := single_le_sum (f := fun j : ℕ => (1 : ℚ) / (2 * j + 1)) (fun j _ => by positivity)
      (mem_range.mpr hn)
    simpa [S] using this
  have hS0 : n = 0 → S = 0 := by intro h0; simp [S, h0]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hS0 hn, mul_zero] at h
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · exact ⟨hm0, hn⟩
      · have := one_le_harmonic hm0; rw [h] at this; norm_num at this
    · have h1 := hS1 hn
      exfalso
      rcases Nat.eq_zero_or_pos m with hm0 | hm0
      · rw [hm0] at h; simp at h; linarith
      · have : m = 1 := by omega
        rw [this] at h; simp [harmonic] at h; linarith
  · exfalso
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hS0 hn, mul_zero] at h
      have := one_le_harmonic (by omega : 0 < m); rw [h] at this; norm_num at this
    · have hSne : S ≠ 0 := by have := hS1 hn; intro e; rw [e] at this; norm_num at this
      have hv := padicValRat_two_harmonic m
      rw [h, padicValRat.mul two_ne_zero hSne] at hv
      have h2 : padicValRat 2 (2 : ℚ) = 1 := by
        simpa using padicValRat.self (p := 2) one_lt_two
      rw [h2] at hv
      have hlog : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (by simpa using hm)
      rcases val_odd_sum n with h0 | h0
      · exact hSne h0
      · have h0' : 0 ≤ padicValRat 2 S := h0
        omega

/-! ### The arithmetic lemma as a premise -/

/-- M7 (ROUNDING.md): for distinct positive rationals `r, s`, `exp (ψ r - ψ s)` is algebraic
only for `{r, s} = {1/2, 1}`. A premise: its proof uses Gauss's digamma theorem and Baker. -/
def DigammaLemma : Prop :=
  ∀ r s : ℚ, 0 < r → 0 < s → r ≠ s → IsAlgebraic ℚ (exp (psi r - psi s)) →
    (r = 1 / 2 ∧ s = 1) ∨ (r = 1 ∧ s = 1 / 2)

theorem alg_of_pow {g : ℝ} {n : ℕ} (hn : 0 < n) {c : ℚ} (h : g ^ n = c) : IsAlgebraic ℚ g :=
  IsAlgebraic.of_pow hn (by rw [h]; exact isAlgebraic_ratCast ℚ c)

/-- The geometric mean of positive rationals is algebraic. -/
theorem alg_geo {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (hq : ∀ i, 0 < (q i : ℝ)) :
    IsAlgebraic ℚ (exp ((∑ i, log (q i : ℝ)) / n)) := by
  refine alg_of_pow hn (c := ∏ i, q i) ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn', Real.exp_sum]
  push_cast
  exact Finset.prod_congr rfl fun i _ => exp_log (hq i)

theorem alg_rat (c : ℚ) : IsAlgebraic ℚ (c : ℝ) := isAlgebraic_ratCast ℚ c

/-! ### Gamma (M8) -/

section Gamma

open CrMle.GammaModel

theorem exp_psi_gamma {n : ℕ} {x : Fin n → ℝ} (hn : 0 < n) (hx : ∀ i, 0 < x i) {a : ℝ}
    (ha : 0 < a) (hroot : G a = gap x) : exp (psi a) = a * exp (meanLog x) / mean x := by
  have hm := mean_pos hn hx
  have : psi a = log a - log (mean x) + meanLog x := by unfold G gap at hroot; linarith
  rw [this, exp_add, exp_sub, exp_log ha, exp_log hm]
  ring

theorem alg_exp_psi_gamma {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (hq : ∀ i, 0 < (q i : ℝ))
    {a : ℚ} (ha : 0 < (a : ℝ)) (hroot : G a = gap (fun i => (q i : ℝ))) :
    IsAlgebraic ℚ (exp (psi a)) := by
  rw [exp_psi_gamma hn hq ha hroot, div_eq_mul_inv]
  have hmean : mean (fun i => (q i : ℝ)) = ((∑ i, q i / n : ℚ) : ℝ) := by
    unfold mean; push_cast; rw [Finset.sum_div]
  rw [hmean]
  exact ((alg_rat a).mul (alg_geo hn q hq)).mul (alg_rat _).inv

/-- Two rational samples with distinct rational shapes have shapes `{1/2, 1}`. -/
theorem gamma_rational_pair (hM7 : DigammaLemma) {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (q : Fin n → ℚ) (q' : Fin n' → ℚ) (hq : ∀ i, 0 < (q i : ℝ)) (hq' : ∀ i, 0 < (q' i : ℝ))
    {a a' : ℚ} (ha : 0 < (a : ℝ)) (ha' : 0 < (a' : ℝ))
    (hroot : G a = gap (fun i => (q i : ℝ))) (hroot' : G a' = gap (fun i => (q' i : ℝ)))
    (hne : a ≠ a') : (a = 1 / 2 ∧ a' = 1) ∨ (a = 1 ∧ a' = 1 / 2) := by
  refine hM7 a a' (by exact_mod_cast ha) (by exact_mod_cast ha') hne ?_
  rw [exp_sub, div_eq_mul_inv]
  exact (alg_exp_psi_gamma hn q hq ha hroot).mul (alg_exp_psi_gamma hn' q' hq' ha' hroot').inv

theorem pair_set {S : Set ℚ}
    (hS : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → (a = 1 / 2 ∧ a' = 1) ∨ (a = 1 ∧ a' = 1 / 2)) :
    S ⊆ {1 / 2, 1} ∨ S.Subsingleton := by
  by_contra h
  rw [not_or, Set.not_subset, Set.Subsingleton] at h
  obtain ⟨⟨c, hc, hc'⟩, h2⟩ := h
  simp only [not_forall] at h2
  obtain ⟨a, ha, a', ha', hne⟩ := h2
  have hpair := hS a ha a' ha' hne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc'
  have hca : c ≠ a := by rcases hpair with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> tauto
  rcases hS c hc a ha hca with ⟨h1, -⟩ | ⟨h1, -⟩ <;> tauto

/-- The rational shapes of all positive rational samples. -/
def ratShapes : Set ℚ :=
  {a | ∃ n, ∃ q : Fin n → ℚ, 0 < n ∧ (∀ i, 0 < (q i : ℝ)) ∧ 0 < (a : ℝ) ∧
    G a = gap (fun i => (q i : ℝ))}

/-- M8: at most one rational shape occurs, unless all lie in `{1/2, 1}`. -/
theorem gamma_rational_shapes (hM7 : DigammaLemma) : ratShapes ⊆ {1 / 2, 1} ∨ ratShapes.Subsingleton :=
  pair_set fun _ ⟨_, q, hn, hq, ha, hr⟩ _ ⟨_, q', hn', hq', ha', hr'⟩ hne =>
    gamma_rational_pair hM7 hn hn' q q' hq hq' ha ha' hr hr' hne

end Gamma

/-! ### Dyadic samples -/

theorem prod_two_zpow {ι : Type*} (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, (2 : ℝ) ^ (e i) = 2 ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ two_ne_zero]

theorem odd_eq_zpow {P : ℕ} (hP : Odd P) {z : ℤ} (h : (P : ℝ) = 2 ^ z) : P = 1 := by
  have hP1 : 1 ≤ P := hP.pos
  rcases lt_or_ge z 0 with hz | hz
  · have : (2 : ℝ) ^ z < 1 := zpow_lt_one_of_neg₀ (by norm_num) hz
    have : (1 : ℝ) ≤ P := by exact_mod_cast hP1
    linarith
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [zpow_natCast] at h
    have h' : P = 2 ^ k := by exact_mod_cast h
    rcases k with _ | k
    · simpa using h'
    · exfalso; rw [h', pow_succ] at hP; exact (Nat.not_even_iff_odd.mpr hP) (even_two.mul_left _)

theorem odd_form {y : ℝ} (hy : 0 < y) (hd : ∃ N : ℕ, ∃ e : ℤ, y = N * 2 ^ e) :
    ∃ m : ℕ, Odd m ∧ ∃ e : ℤ, y = m * 2 ^ e := by
  obtain ⟨N, e, rfl⟩ := hd
  have hN : N ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN
  refine ⟨m, hm, e + k, ?_⟩
  rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring

/-- Positive dyadic numbers whose product is a power of two are powers of two. -/
theorem pow2_of_prod {n : ℕ} (y : Fin n → ℝ) (hpos : ∀ i, 0 < y i)
    (hd : ∀ i, ∃ N : ℕ, ∃ e : ℤ, y i = N * 2 ^ e) {z : ℤ} (hprod : ∏ i, y i = 2 ^ z) :
    ∀ i, ∃ e : ℤ, y i = 2 ^ e := by
  choose m hm e he using fun i => odd_form (hpos i) (hd i)
  have hprod' : ((∏ i, m i : ℕ) : ℝ) = 2 ^ (z - ∑ i, e i) := by
    rw [zpow_sub₀ two_ne_zero, ← hprod, ← prod_two_zpow, eq_div_iff (by positivity)]
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (he i).symm
  have hodd : Odd (∏ i, m i) :=
    Finset.prod_induction m Odd (fun a b ha hb => ha.mul hb) odd_one (fun i _ => hm i)
  have h1 := odd_eq_zpow hodd hprod'
  intro i
  have : m i = 1 := Nat.dvd_one.mp (h1 ▸ Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  exact ⟨e i, by rw [he i, this]; simp⟩

theorem one_sub_dyadic {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hd : ∃ N : ℕ, ∃ e : ℤ, x = N * 2 ^ e) : ∃ N : ℕ, ∃ e : ℤ, 1 - x = N * 2 ^ e := by
  obtain ⟨N, e, rfl⟩ := hd
  have hN : (1 : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at h0; simp at h0
    · exact_mod_cast h
  have he : e < 0 := by
    by_contra hc; rw [not_lt] at hc
    have : (1 : ℝ) ≤ 2 ^ e := one_le_zpow₀ (by norm_num) hc
    nlinarith
  obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat he.le
  have hk2 : (2 : ℝ) ^ e * 2 ^ k = 1 := by
    rw [hk, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  have hlt : N < 2 ^ k := by
    have : (N : ℝ) < 2 ^ k := by
      have := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 2 ^ k)
      rw [mul_assoc, hk2, mul_one, one_mul] at this; exact this
    exact_mod_cast this
  refine ⟨2 ^ k - N, e, ?_⟩
  rw [Nat.cast_sub hlt.le]
  push_cast
  linear_combination -hk2

theorem half_of_pow2 {x : ℝ} {e f : ℤ} (hx : x = 2 ^ e) (hy : 1 - x = 2 ^ f) (h1 : x < 1) :
    x = 1 / 2 := by
  have hneg : ∀ {g : ℤ}, (2 : ℝ) ^ g < 1 → g ≤ -1 := fun {g} hg => by
    by_contra hc; rw [not_le] at hc
    have : (1 : ℝ) ≤ 2 ^ g := one_le_zpow₀ (by norm_num) (by omega)
    linarith
  have he := hneg (hx ▸ h1)
  have hf := hneg (show (2 : ℝ) ^ f < 1 by rw [← hy]; linarith [hx ▸ (zpow_pos two_pos e)])
  have hfv : (2 : ℝ) ^ f ≤ 1 / 2 := by
    calc (2 : ℝ) ^ f ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hf
      _ = 1 / 2 := by norm_num
  rcases eq_or_lt_of_le he with he' | he'
  · rw [hx, he']; norm_num
  · have : (2 : ℝ) ^ e ≤ 1 / 4 := by
      calc (2 : ℝ) ^ e ≤ 2 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    linarith

/-- Dyadic samples in `(0, 1)` cannot have both geometric means equal to `1/4`. -/
theorem not_quarter_quarter {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (h0 : ∀ i, 0 < x i)
    (h1 : ∀ i, x i < 1) (hd : ∀ i, ∃ N : ℕ, ∃ e : ℤ, x i = N * 2 ^ e)
    (hp : ∏ i, x i = (1 / 4) ^ n) (hq : ∏ i, (1 - x i) = (1 / 4) ^ n) : False := by
  have hz : ((1 : ℝ) / 4) ^ n = 2 ^ (-(2 * n : ℤ)) := by
    rw [zpow_neg, show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
    norm_num
    rw [div_pow, one_pow, one_div]
  rw [hz] at hp hq
  have ex := pow2_of_prod x h0 hd hp
  have ey := pow2_of_prod (fun i => 1 - x i) (fun i => by linarith [h1 i])
    (fun i => one_sub_dyadic (h0 i) (h1 i) (hd i)) hq
  have hhalf : ∀ i, x i = 1 / 2 := fun i => by
    obtain ⟨e, he⟩ := ex i
    obtain ⟨f, hf⟩ := ey i
    exact half_of_pow2 he hf (h1 i)
  rw [← hz] at hp
  simp only [hhalf, prod_const, card_univ, Fintype.card_fin] at hp
  have : ((1 : ℝ) / 2) ^ n < ((1 : ℝ) / 2) ^ n * 1 := by
    rw [show ((1 : ℝ) / 4) ^ n = ((1 : ℝ) / 2) ^ n * (1 / 2) ^ n by
      rw [← mul_pow]; norm_num] at hp
    have hlt : ((1 : ℝ) / 2) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hn.ne'
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n]
  linarith

/-! ### Beta (M10, M11) -/

section Beta

open CrMle.BetaModel

theorem exp_meanL_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (h0 : ∀ i, 0 < x i) :
    exp (meanL x) ^ n = ∏ i, x i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold meanL
  rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn', Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_log (h0 i)

theorem exp_meanM_pow {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (h1 : ∀ i, x i < 1) :
    exp (meanM x) ^ n = ∏ i, (1 - x i) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold meanM
  rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hn', Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => exp_log (by linarith [h1 i])

theorem alg_exp_meanL {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (h0 : ∀ i, 0 < (q i : ℝ)) :
    IsAlgebraic ℚ (exp (meanL fun i => (q i : ℝ))) :=
  alg_of_pow hn (c := ∏ i, q i) (by rw [exp_meanL_pow hn _ h0]; push_cast; rfl)

theorem alg_exp_meanM {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (h1 : ∀ i, (q i : ℝ) < 1) :
    IsAlgebraic ℚ (exp (meanM fun i => (q i : ℝ))) :=
  alg_of_pow hn (c := ∏ i, (1 - q i)) (by rw [exp_meanM_pow hn _ h1]; push_cast; rfl)

variable {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (h0 : ∀ i, 0 < (q i : ℝ)) (h1 : ∀ i, (q i : ℝ) < 1)

include hn h0 h1 in
/-- M10: the two Beta shapes of a dyadic sample in `(0, 1)` are not both rational. -/
theorem beta_not_both_rational (hM7 : DigammaLemma)
    (hd : ∀ i, ∃ N : ℕ, ∃ e : ℤ, (q i : ℝ) = N * 2 ^ e) {r s : ℚ}
    (hmle : IsMLE (fun i => (q i : ℝ)) r s) : False := by
  obtain ⟨hr, hs, hF, hH⟩ := (isMLE_iff hn).mp hmle
  set x : Fin n → ℝ := fun i => (q i : ℝ)
  have hsum : ((r + s : ℚ) : ℝ) = (r : ℝ) + s := by push_cast; ring
  have hF' : exp (psi ((r + s : ℚ) : ℝ) - psi r) = (exp (meanL x))⁻¹ := by
    rw [← exp_neg, hsum]; congr 1; unfold F at hF; linarith
  have hH' : exp (psi ((r + s : ℚ) : ℝ) - psi s) = (exp (meanM x))⁻¹ := by
    rw [← exp_neg, hsum]; congr 1; unfold H at hH; linarith
  have hrq : (0 : ℚ) < r := by exact_mod_cast hr
  have hsq : (0 : ℚ) < s := by exact_mod_cast hs
  have hA := hM7 (r + s) r (by linarith) hrq (by intro e; linarith)
    (by rw [hF']; exact (alg_exp_meanL hn q h0).inv)
  have hB := hM7 (r + s) s (by linarith) hsq (by intro e; linarith)
    (by rw [hH']; exact (alg_exp_meanM hn q h1).inv)
  have hr2 : r = 1 / 2 ∧ r + s = 1 := by
    rcases hA with ⟨h, h'⟩ | ⟨h, h'⟩
    · exfalso; linarith
    · exact ⟨h', h⟩
  have hs2 : s = 1 / 2 := by
    rcases hB with ⟨h, h'⟩ | ⟨h, h'⟩
    · exfalso; linarith
    · exact h'
  have e1 : ((r + s : ℚ) : ℝ) = 1 := by rw [hr2.2]; norm_num
  have e2 : (r : ℝ) = 1 / 2 := by rw [hr2.1]; norm_num
  have e3 : (s : ℝ) = 1 / 2 := by rw [hs2]; norm_num
  rw [e1, e2, exp_psi_one_half] at hF'
  rw [e1, e3, exp_psi_one_half] at hH'
  have hL : exp (meanL x) = 1 / 4 := by rw [one_div, hF', inv_inv]
  have hM : exp (meanM x) = 1 / 4 := by rw [one_div, hH', inv_inv]
  have hp := exp_meanL_pow hn x h0
  have hq := exp_meanM_pow hn x h1
  rw [hL] at hp
  rw [hM] at hq
  exact not_quarter_quarter hn x h0 h1 hd hp.symm hq.symm

/-- Hypothesis B of ROUNDING.md, for a set `Q` of positive rational rounding boundaries. -/
def HypB (Q : Set ℚ) : Prop :=
  ∀ c ∈ Q, ∀ t : ℝ, 0 < t → Irrational t →
    ¬ (IsAlgebraic ℚ (exp (psi t - psi c)) ∧ IsAlgebraic ℚ (exp (psi (t + c) - psi c)))

include hn h0 h1 in
/-- M11: under hypothesis B no Beta shape of a dyadic sample in `(0, 1)` is a boundary. -/
theorem beta_no_tie (hM7 : DigammaLemma) {Q : Set ℚ} (hB : HypB Q)
    (hd : ∀ i, ∃ N : ℕ, ∃ e : ℤ, (q i : ℝ) = N * 2 ^ e) {a b : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) a b) : ∀ c ∈ Q, a ≠ c ∧ b ≠ c := by
  obtain ⟨ha, hb, hF, hH⟩ := (isMLE_iff hn).mp hmle
  set x : Fin n → ℝ := fun i => (q i : ℝ)
  have gL := alg_exp_meanL hn q h0
  have gM := alg_exp_meanM hn q h1
  intro c hc
  constructor
  · rintro rfl
    have hirr : Irrational b := by
      rintro ⟨s, rfl⟩
      exact beta_not_both_rational hn q h0 h1 hM7 hd hmle
    refine hB c hc b hb hirr ⟨?_, ?_⟩
    · have : psi b - psi c = meanM x - meanL x := by unfold F at hF; unfold H at hH; linarith
      rw [this, exp_sub, div_eq_mul_inv]; exact gM.mul gL.inv
    · have : psi (b + c) - psi c = -meanL x := by
        unfold F at hF; rw [add_comm]; linarith
      rw [this, exp_neg]; exact gL.inv
  · rintro rfl
    have hirr : Irrational a := by
      rintro ⟨r, rfl⟩
      exact beta_not_both_rational hn q h0 h1 hM7 hd hmle
    refine hB c hc a ha hirr ⟨?_, ?_⟩
    · have : psi a - psi c = meanL x - meanM x := by unfold F at hF; unfold H at hH; linarith
      rw [this, exp_sub, div_eq_mul_inv]; exact gL.mul gM.inv
    · have : psi (a + c) - psi c = -meanM x := by unfold H at hH; linarith
      rw [this, exp_neg]; exact gM.inv

end Beta

end CrMle.Ties
