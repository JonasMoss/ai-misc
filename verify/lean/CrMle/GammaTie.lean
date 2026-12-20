import CrMle.Baker
import CrMle.Strict

/-!
# Gamma ties (M9)

For a rational sample, the Gamma shape `a` solves `ψ(a) = log a - log m + mean log x`. If `a`
were rational, Gauss's formula would express Euler's constant as a rational number plus an
algebraic combination of logarithms of algebraic numbers (`gamma_decomp`).

* `HypG`: hypothesis G, `γ ∉ ℚ + B` with `B` the algebraic span of logarithms of algebraic
  numbers, `iπ` included. A conjecture, not a theorem.
* `shape_irrational`, `gamma_no_tie` (M9): under G, the shape is irrational, so no shape,
  rate or scale of a nonconstant rational sample is a rational number, in particular no
  rounding boundary.
* `gamma_transcendental`: from Baker's theorem alone, a rational shape would make `γ`
  transcendental. The rational part `R` is `0` or at least `1`, while `1/2 < γ < 2/3`.
* `strict_shape`, `strict_rate`, `strict_scale`: M12 for the Gamma searches with the no-tie
  premise discharged by G.
-/

open Real Filter Topology Finset
open CrMle.Baker CrMle.GammaModel

namespace CrMle.GammaTie

/-- Logarithms of algebraic numbers, any branch. -/
def LogSet : Set ℂ := {z | IsAlgebraic ℚ (Complex.exp z)}

/-- The algebraic span of logarithms of algebraic numbers. -/
noncomputable def Bspan : Submodule A ℂ := Submodule.span A LogSet

/-- **Hypothesis G**: Euler's constant is not a rational number plus an algebraic combination
of logarithms of algebraic numbers. A premise. -/
def HypG : Prop := ∀ (r : ℚ) (z : ℂ), z ∈ Bspan → (eulerMascheroniConstant : ℂ) ≠ r + z

theorem Λ_le : Λ ≤ Bspan := Submodule.span_mono fun _ hz => hz.2

theorem smul_B {c : ℂ} (hc : c ∈ A) {z : ℂ} (hz : z ∈ Bspan) : c * z ∈ Bspan :=
  Submodule.smul_mem Bspan (⟨c, hc⟩ : A) hz

theorem piI_mem : (π : ℂ) * Complex.I ∈ Bspan := by
  refine Submodule.subset_span ?_
  show IsAlgebraic ℚ (Complex.exp (π * Complex.I))
  rw [Complex.exp_pi_mul_I]; exact isAlgebraic_one.neg

theorem piI_eq (c : ℂ) : (-Complex.I * c) * (π * Complex.I) = c * π := by
  linear_combination (-(c * π)) * Complex.I_sq

section
variable {n : ℕ} (hn : 0 < n) (q : Fin n → ℚ) (hq : ∀ i, 0 < (q i : ℝ))
include hn hq

omit hn hq in
theorem mean_rat : mean (fun i => (q i : ℝ)) = ((∑ i, q i / n : ℚ) : ℝ) := by
  unfold mean; push_cast; rw [Finset.sum_div]

omit hn in
theorem meanLog_mem : ((meanLog (fun i => (q i : ℝ)) : ℝ) : ℂ) ∈ Λ := by
  have e : ((meanLog (fun i => (q i : ℝ)) : ℝ) : ℂ) =
      ∑ i, ((1 / n : ℚ) : ℂ) * ((log (q i) : ℝ) : ℂ) := by
    unfold meanLog; push_cast; rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  exact sum_mem fun i _ => smul_log_mem (rat_mem _)
    (ofReal_log_mem (hq i) (mem_A.mp (by exact_mod_cast rat_mem (q i))))

/-- A rational shape puts `γ` in `R + Λ + ℚ̄ π`, by Gauss's formula and the score equation. -/
theorem gamma_decomp {a : ℚ} (ha : 0 < a) (hroot : G a = gap (fun i => (q i : ℝ))) :
    ∃ (t : ℚ) (k : ℕ) (y : ℂ), 0 < t ∧ t ≤ 1 ∧ y ∈ Λ ∧
      (eulerMascheroniConstant : ℂ) = (R t k : ℂ) + y + coef t * π := by
  obtain ⟨k, t, ht0, ht1, rfl⟩ := split ha
  obtain ⟨x, hx, hxe⟩ := decomp ht0 ht1
  have hm := mean_pos hn hq
  have hpsi : psi t + (R t k : ℝ) = log ((t + k : ℚ) : ℝ) - log (mean (fun i => (q i : ℝ))) +
      meanLog (fun i => (q i : ℝ)) := by
    rw [← psi_split ht0]; unfold G gap at hroot; linarith
  refine ⟨t, k, x - ((log ((t + k : ℚ) : ℝ) : ℝ) : ℂ) +
    ((log (mean (fun i => (q i : ℝ))) : ℝ) : ℂ) - ((meanLog (fun i => (q i : ℝ)) : ℝ) : ℂ),
    ht0, ht1, ?_, ?_⟩
  · refine sub_mem (add_mem (sub_mem hx ?_) ?_) (meanLog_mem q hq)
    · exact ofReal_log_mem (by exact_mod_cast ha) (mem_A.mp (by exact_mod_cast rat_mem _))
    · rw [mean_rat q] at hm ⊢
      exact ofReal_log_mem hm (mem_A.mp (by exact_mod_cast rat_mem _))
  · have h := congrArg (fun r : ℝ => (r : ℂ)) hpsi
    simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_ratCast] at h
    linear_combination hxe - h

/-- M9, core: under hypothesis G the shape of a rational sample is irrational. -/
theorem shape_irrational (hG : HypG) {a : ℚ} (ha : 0 < a)
    (hroot : G a = gap (fun i => (q i : ℝ))) : False := by
  obtain ⟨t, k, y, -, -, hy, he⟩ := gamma_decomp hn q hq ha hroot
  refine hG (R t k) (y + (-Complex.I * coef t) * (π * Complex.I))
    (add_mem (Λ_le hy) (smul_B (mul_mem (neg_mem I_mem) (coef_mem t)) piI_mem)) ?_
  rw [he, piI_eq]; ring

/-- From Baker alone: a rational shape would make Euler's constant transcendental. -/
theorem gamma_transcendental (hB : BakerTheorem) {a : ℚ} (ha : 0 < a)
    (hroot : G a = gap (fun i => (q i : ℝ))) : ¬ IsAlgebraic ℚ eulerMascheroniConstant := by
  intro hγ
  have hγc : (eulerMascheroniConstant : ℂ) ∈ A := by
    have := hγ.algebraMap (S := ℝ) (A := ℂ)
    exact mem_A.mpr (by simpa using this)
  obtain ⟨t, k, y, ht0, ht1, hy, he⟩ := gamma_decomp hn q hq ha hroot
  obtain ⟨h0, -⟩ := baker_real hB hy (sub_mem (rat_mem (R t k)) hγc)
    (mul_mem (neg_mem I_mem) (coef_mem t)) (by rw [piI_eq]; linear_combination -he)
  have hR : (R t k : ℝ) = eulerMascheroniConstant := by
    have : ((R t k : ℝ) : ℂ) = (eulerMascheroniConstant : ℂ) := by
      rw [Complex.ofReal_ratCast]; linear_combination h0
    exact_mod_cast this
  have g1 := one_half_lt_eulerMascheroniConstant
  have g2 := eulerMascheroniConstant_lt_two_thirds
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [R] at hR; linarith
  · have h1 : 1 / (t + (0 : ℕ)) ≤ R t k :=
      single_le_sum (f := fun j : ℕ => 1 / (t + j)) (fun j _ => by positivity) (mem_range.mpr hk)
    have h2 : (1 : ℚ) ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
    simp only [Nat.cast_zero, add_zero] at h1
    have : (1 : ℝ) ≤ R t k := by exact_mod_cast h2.trans h1
    linarith

/-- **M9**: under hypothesis G, no shape, rate or scale of a nonconstant positive rational
sample is rational, so none lies on a binary rounding boundary. -/
theorem gamma_no_tie (hG : HypG) (hnc : ∃ i j, (q i : ℝ) ≠ q j) {a b : ℝ}
    (hmle : IsMLE (fun i => (q i : ℝ)) a b) (c : ℚ) : a ≠ c ∧ b ≠ c ∧ 1 / b ≠ c := by
  obtain ⟨ha, hroot, hb⟩ := (isMLE_iff hn hq hnc).mp hmle
  have key : ∀ c' : ℚ, a ≠ c' := fun c' hac => by
    rw [hac] at ha hroot
    exact shape_irrational hn q hq hG (by exact_mod_cast ha) hroot
  have hm := mean_pos hn hq
  rw [mean_rat q] at hb hm
  set M := ∑ i, q i / n
  refine ⟨key c, fun hbc => key (c * M) ?_, fun hbc => key (M / c) ?_⟩
  · rw [hbc, eq_div_iff hm.ne'] at hb; push_cast; linarith
  · have hc0 : (c : ℝ) ≠ 0 := by
      intro h0; rw [h0, hb] at hbc
      have : 0 < 1 / (a / (M : ℝ)) := by positivity
      linarith
    rw [hb, one_div_div, div_eq_iff ha.ne'] at hbc
    push_cast; field_simp; linarith

/-! ### M12 for Gamma under hypothesis G -/

variable (f : Format) {lo hi : ℕ → ℝ → ℝ} (hG : HypG) (hnc : ∃ i j, (q i : ℝ) ≠ q j)
  {a b : ℝ} (hmle : IsMLE (fun i => (q i : ℝ)) a b)
include hG hnc hmle

theorem no_mid (c : ℕ) (x : ℝ) (hx : x = a ∨ x = b ∨ x = 1 / b) : f.mid c ≠ x := by
  have h := gamma_no_tie hn q hq hG hnc hmle (Strict.midQ f c)
  rw [Strict.midQ_cast] at h
  rcases hx with rfl | rfl | rfl
  · exact h.1.symm
  · exact h.2.1.symm
  · exact h.2.2.symm

/-- The strict shape search terminates with the nearest word of the shape, under G. -/
theorem strict_shape (henc : ∀ p z, lo p z ≤ G z - gap (fun i => (q i : ℝ)) ∧
      G z - gap (fun i => (q i : ℝ)) ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0)) :
    ∃ p k, (∀ r < p, f.locate false (f.encOracle lo hi r) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE a k := by
  obtain ⟨ha, hroot, -⟩ := (isMLE_iff hn hq hnc).mp hmle
  exact Strict.gamma_shape f ha hroot henc hconv
    fun k _ => no_mid hn q hq f hG hnc hmle k a (Or.inl rfl)

/-- The strict rate search terminates with the nearest word of the rate, under G. -/
theorem strict_rate (henc : ∀ p z, lo p z ≤ G (z * mean (fun i => (q i : ℝ))) -
      gap (fun i => (q i : ℝ)) ∧
      G (z * mean (fun i => (q i : ℝ))) - gap (fun i => (q i : ℝ)) ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0)) :
    ∃ p k, (∀ r < p, f.locate false (f.encOracle lo hi r) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE b k := by
  obtain ⟨ha, hroot, hb⟩ := (isMLE_iff hn hq hnc).mp hmle
  rw [hb]
  exact Strict.gamma_rate f ha hroot (mean_pos hn hq) henc hconv
    fun k _ => hb ▸ no_mid hn q hq f hG hnc hmle k b (Or.inr (Or.inl rfl))

/-- The strict scale search terminates with the nearest word of the scale, under G. -/
theorem strict_scale (henc : ∀ p z, lo p z ≤ gap (fun i => (q i : ℝ)) -
      G (mean (fun i => (q i : ℝ)) / z) ∧
      gap (fun i => (q i : ℝ)) - G (mean (fun i => (q i : ℝ)) / z) ≤ hi p z)
    (hconv : ∀ z, Tendsto (fun p => hi p z - lo p z) atTop (𝓝 0)) :
    ∃ p k, (∀ r < p, f.locate false (f.encOracle lo hi r) 0 f.inf = none) ∧
      f.locate false (f.encOracle lo hi p) 0 f.inf = some (k, true) ∧ f.IsRNE (1 / b) k := by
  obtain ⟨ha, hroot, hb⟩ := (isMLE_iff hn hq hnc).mp hmle
  have e : 1 / b = mean (fun i => (q i : ℝ)) / a := by rw [hb, one_div_div]
  rw [e]
  exact Strict.gamma_scale f ha hroot (mean_pos hn hq) henc hconv
    fun k _ => e ▸ no_mid hn q hq f hG hnc hmle k (1 / b) (Or.inr (Or.inr rfl))

end

end CrMle.GammaTie
