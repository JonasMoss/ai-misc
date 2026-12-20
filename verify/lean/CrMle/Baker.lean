import CrMle.Ties
import CrMle.Gauss

/-!
# The digamma lemma (M7) from Baker's theorem

M7: for distinct positive rationals `r, s`, `exp (ψ r - ψ s)` is algebraic only for
`{r, s} = {1/2, 1}`. Here it is proved (`digammaLemma`) from Baker's theorem, stated as the
premise `BakerTheorem`, and Gauss's digamma theorem (`CrMle.Gauss.gauss`). The steps follow
ROUNDING.md:

* `baker_real`: if `β₀ + x + γ πi = 0` with `β₀, γ` algebraic and `x` an algebraic combination
  of real logarithms of positive algebraic numbers (`x ∈ Λ`), then `β₀ = γ = 0`. A rational
  basis is extracted from the logarithms and `πi = log(-1)` adjoined; it stays independent
  because it is not real.
* `cos_mem`, `sin_mem`, `cot_mem`: values at rational multiples of `π` are algebraic.
* `decomp`: `ψ(t) = -γ + x + c(t) π` with `x ∈ Λ` and `c(t) = -cot(πt)/2`, for rational
  `t ∈ (0, 1]`, by Gauss.
* `digammaLemma`: with `r = t + m`, `ψ(r) = ψ(t) + R(t, m)`. Baker makes the rational parts and
  the coefficients of `π` agree; `cot_cases` leaves `t = t'` (then `m = m'`) or
  `{t, t'} = {1, 1/2}`, which `Ties.harmonic_eq_odd` settles.

Every result in `CrMle.Ties` and `CrMle.Strict` that takes `DigammaLemma` therefore holds
with `BakerTheorem` in its place.
-/

open Real Filter Topology Finset

namespace CrMle.Baker

/-- **Baker's theorem** (Baker 1966; Baker–Wüstholz, *Logarithmic Forms and Diophantine
Geometry*, Theorem 2.1). If complex numbers `λ`, each with algebraic exponential (a logarithm
of an algebraic number, any branch), are linearly independent over `ℚ`, then `1` and the `λ`
are linearly independent over the algebraic numbers. A premise. -/
def BakerTheorem : Prop :=
  ∀ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ (Complex.exp z)) → LinearIndepOn ℚ id (S : Set ℂ) →
    ∀ (β₀ : ℂ) (β : ℂ → ℂ), IsAlgebraic ℚ β₀ → (∀ z ∈ S, IsAlgebraic ℚ (β z)) →
      β₀ + ∑ z ∈ S, β z * z = 0 → β₀ = 0 ∧ ∀ z ∈ S, β z = 0

/-- The algebraic numbers in `ℂ`. -/
noncomputable abbrev A : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

theorem mem_A {z : ℂ} : z ∈ A ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

/-- Real logarithms of positive algebraic numbers. -/
def Lr : Set ℂ := {z | z.im = 0 ∧ IsAlgebraic ℚ (Complex.exp z)}

/-- Algebraic linear combinations of real logarithms of positive algebraic numbers. -/
noncomputable def Λ : Submodule A ℂ := Submodule.span A Lr

theorem ofReal_log_mem {x : ℝ} (hx : 0 < x) (ha : IsAlgebraic ℚ (x : ℂ)) :
    ((Real.log x : ℝ) : ℂ) ∈ Λ := by
  refine Submodule.subset_span ⟨Complex.ofReal_im _, ?_⟩
  rwa [← Complex.ofReal_exp, Real.exp_log hx]

theorem smul_log_mem {c : ℂ} (hc : c ∈ A) {z : ℂ} (hz : z ∈ Λ) : c * z ∈ Λ :=
  Submodule.smul_mem Λ (⟨c, hc⟩ : A) hz

/-- Every element of the rational span of real numbers is real. -/
theorem im_of_span {T : Set ℂ} (hT : ∀ z ∈ T, z.im = 0) {z : ℂ}
    (hz : z ∈ Submodule.span ℚ T) : z.im = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => rw [Rat.smul_def, Complex.mul_im]; simp [hx]

/-- The consequence of Baker's theorem used for M7: in a vanishing sum of an algebraic number,
an element of `Λ` and an algebraic multiple of `πi`, the algebraic number and the multiple
vanish. -/
theorem baker_real (hB : BakerTheorem) {x : ℂ} (hx : x ∈ Λ) {β₀ γ : ℂ} (h0 : β₀ ∈ A) (hγ : γ ∈ A)
    (h : β₀ + x + γ * (π * Complex.I) = 0) : β₀ = 0 ∧ γ = 0 := by
  classical
  -- `x` is a finite algebraic combination of real logarithms
  obtain ⟨T, hTL, hxT⟩ := Submodule.mem_span_finite_of_mem_span hx
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hxT
  -- a rational basis of the span of `T`
  obtain ⟨b, hbT, hspan, hind⟩ := exists_linearIndependent ℚ (T : Set ℂ)
  have hbfin : b.Finite := (T.finite_toSet).subset hbT
  set B := hbfin.toFinset
  have hB' : (B : Set ℂ) = b := hbfin.coe_toFinset
  set μ : ℂ := π * Complex.I
  have hμ : μ ∉ Submodule.span ℚ (B : Set ℂ) := by
    intro hm
    have := im_of_span (fun z hz => (hTL (hbT (hB' ▸ hz))).1) hm
    simp [μ, pi_ne_zero] at this
  have hμB : μ ∉ B := fun hm => hμ (Submodule.subset_span hm)
  have hind' : LinearIndepOn ℚ id ((insert μ B : Finset ℂ) : Set ℂ) := by
    rw [Finset.coe_insert, hB']
    exact LinearIndepOn.id_insert hind (by rwa [hB'] at hμ)
  -- each element of `T` in the basis
  have hc : ∀ z ∈ T, ∃ c : ℂ → ℚ, ∑ w ∈ B, c w • w = z := fun z hz => by
    have : z ∈ Submodule.span ℚ (B : Set ℂ) := by
      rw [hB', hspan]; exact Submodule.subset_span hz
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp this
    exact ⟨c, hc⟩
  choose! c hcz using hc
  set β : ℂ → ℂ := fun w => if w = μ then γ else ∑ z ∈ T, (f z : ℂ) * (c z w : ℂ)
  have hβB : ∀ w ∈ B, β w = ∑ z ∈ T, (f z : ℂ) * (c z w : ℂ) := fun w hw => by
    have hwμ : ¬ w = μ := fun e => hμB (e ▸ hw)
    simp only [β, hwμ, ↓reduceIte]
  have hxB : x = ∑ w ∈ B, β w * w := by
    calc x = ∑ z ∈ T, (f z : ℂ) * ∑ w ∈ B, (c z w : ℂ) * w := by
          rw [← hf]
          refine sum_congr rfl fun z hz => ?_
          rw [show f z • z = (f z : ℂ) * z from rfl]
          have e := hcz z hz
          simp only [Rat.smul_def] at e
          rw [e]
      _ = ∑ w ∈ B, (∑ z ∈ T, (f z : ℂ) * (c z w : ℂ)) * w := by
          simp_rw [mul_sum, sum_mul]
          rw [sum_comm]
          exact sum_congr rfl fun w _ => sum_congr rfl fun z _ => by ring
      _ = ∑ w ∈ B, β w * w := sum_congr rfl fun w hw => by rw [hβB w hw]
  have hsum : β₀ + ∑ w ∈ insert μ B, β w * w = 0 := by
    rw [sum_insert hμB, ← hxB]
    have : β μ = γ := by simp [β]
    rw [this]
    linear_combination h
  have halg : ∀ w ∈ insert μ B, IsAlgebraic ℚ (β w) := by
    intro w hw
    rw [← mem_A]
    by_cases hwμ : w = μ
    · simp only [β, hwμ, ↓reduceIte]; exact hγ
    · simp only [β, hwμ, ↓reduceIte]
      exact sum_mem fun z _ => mul_mem (f z).2 (mem_A.mpr (isAlgebraic_ratCast ℚ _))
  have hexp : ∀ w ∈ insert μ B, IsAlgebraic ℚ (Complex.exp w) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rw [Complex.exp_pi_mul_I]; exact isAlgebraic_one.neg
    · exact (hTL (hbT (hB' ▸ hw))).2
  obtain ⟨h0', hβ⟩ := hB _ hexp hind' β₀ β (mem_A.mp h0) halg hsum
  refine ⟨h0', ?_⟩
  have := hβ μ (Finset.mem_insert_self _ _)
  simpa [β] using this

/-! ### Algebraic values at rational multiples of `π` -/

theorem rat_mem (q : ℚ) : (q : ℂ) ∈ A := mem_A.mpr (isAlgebraic_ratCast ℚ q)

theorem I_mem : Complex.I ∈ A :=
  mem_A.mpr (IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; exact isAlgebraic_one.neg))

theorem exp_mem (q : ℚ) : Complex.exp (↑(π * q) * Complex.I) ∈ A := by
  refine mem_A.mpr (IsAlgebraic.of_pow (n := 2 * q.den) (by positivity) ?_)
  have h : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  rw [← Complex.exp_natCast_mul, show ((2 * q.den : ℕ) : ℂ) * (↑(π * q) * Complex.I) =
    (q.num : ℂ) * (2 * π * Complex.I) by push_cast; linear_combination (2 * π * Complex.I) * h,
    Complex.exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

theorem exp_neg_mem (q : ℚ) : Complex.exp (-↑(π * q) * Complex.I) ∈ A := by
  have := exp_mem (-q)
  rwa [show (↑(π * ((-q : ℚ) : ℝ)) : ℂ) = -↑(π * q) by push_cast; ring] at this

theorem cos_mem (q : ℚ) : ((cos (π * q) : ℝ) : ℂ) ∈ A := by
  rw [Complex.ofReal_cos, show Complex.cos ↑(π * q) =
    (Complex.exp (↑(π * q) * Complex.I) + Complex.exp (-↑(π * q) * Complex.I)) / (2 : ℚ) by
    rw [← Complex.two_cos]; push_cast; ring]
  exact div_mem (add_mem (exp_mem q) (exp_neg_mem q)) (rat_mem 2)

theorem sin_mem (q : ℚ) : ((sin (π * q) : ℝ) : ℂ) ∈ A := by
  rw [Complex.ofReal_sin, show Complex.sin ↑(π * q) =
    (Complex.exp (-↑(π * q) * Complex.I) - Complex.exp (↑(π * q) * Complex.I)) * Complex.I /
      (2 : ℚ) by rw [← Complex.two_sin]; push_cast; ring]
  exact div_mem (mul_mem (sub_mem (exp_neg_mem q) (exp_mem q)) I_mem) (rat_mem 2)

theorem cot_mem (q : ℚ) : ((cot (π * q) : ℝ) : ℂ) ∈ A := by
  rw [cot_eq_cos_div_sin, Complex.ofReal_div]
  exact div_mem (cos_mem q) (sin_mem q)

/-! ### `ψ` at a rational in `(0, 1]` -/

theorem psi_one : psi 1 = -eulerMascheroniConstant := by
  have h := Gauss.gauss_complex (p := 1) (q := 1) le_rfl le_rfl
  simp only [Nat.cast_one, div_one, Real.log_one, Complex.ofReal_zero, sub_zero,
    Finset.Ico_self, sum_empty, add_zero] at h
  exact_mod_cast h

/-- The coefficient of `π` in `ψ(t)`: `-cot(πt)/2`, which is `0` at `t = 1` in Lean. -/
noncomputable def coef (t : ℚ) : ℂ := ((-cot (π * t) / 2 : ℝ) : ℂ)

theorem coef_mem (t : ℚ) : coef t ∈ A := by
  rw [coef, Complex.ofReal_div, Complex.ofReal_neg]
  exact div_mem (neg_mem (cot_mem t)) (by exact_mod_cast rat_mem 2)

/-- `ψ(t) = -γ + x + c(t) π` with `x ∈ Λ`, for rational `t ∈ (0, 1]` (Gauss). -/
theorem decomp {t : ℚ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ∃ x ∈ Λ, ((psi t : ℝ) : ℂ) = -(eulerMascheroniConstant : ℂ) + x + coef t * π := by
  rcases h1.eq_or_lt with rfl | hlt
  · refine ⟨0, zero_mem _, ?_⟩
    simp [psi_one, coef, cot_eq_cos_div_sin]
  set p := t.num.toNat
  set q := t.den
  have hnum : 0 < t.num := Rat.num_pos.mpr h0
  have hpz : (p : ℤ) = t.num := Int.toNat_of_nonneg hnum.le
  have hp : 1 ≤ p := by omega
  have hpq : p < q := by
    have h1 : (t.num : ℚ) < t.den := by
      rw [← Rat.mul_den_eq_num t]
      have : (0 : ℚ) < t.den := by exact_mod_cast t.den_pos
      nlinarith
    have : t.num < (t.den : ℤ) := by exact_mod_cast h1
    omega
  have htpq : (t : ℝ) = p / q := by
    rw [Rat.cast_def]; congr 1; exact_mod_cast hpz.symm
  have hqR : (0 : ℝ) < q := by exact_mod_cast t.den_pos
  have hg := Gauss.gauss hp hpq
  rw [← htpq] at hg
  refine ⟨-((Real.log q : ℝ) : ℂ) + ∑ k ∈ Ico 1 q,
    ((cos (2 * π * k * p / q) : ℝ) : ℂ) * ((Real.log (2 * sin (π * k / q)) : ℝ) : ℂ), ?_, ?_⟩
  · refine add_mem (neg_mem (ofReal_log_mem hqR (mem_A.mp (by exact_mod_cast rat_mem (q : ℚ))))) ?_
    refine sum_mem fun k hk => ?_
    obtain ⟨hk1, hkq⟩ := mem_Ico.mp hk
    have hc : ((cos (2 * π * k * p / q) : ℝ) : ℂ) ∈ A := by
      have := cos_mem (2 * k * p / q)
      rwa [show π * ((2 * k * p / q : ℚ) : ℝ) = 2 * π * k * p / q by push_cast; ring] at this
    have hs : 0 < sin (π * k / q) := by
      apply sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < k := by exact_mod_cast hk1
        positivity
      · rw [div_lt_iff₀ hqR]; have : (k : ℝ) < q := by exact_mod_cast hkq
        nlinarith [pi_pos]
    have hsa : ((2 * sin (π * k / q) : ℝ) : ℂ) ∈ A := by
      have := sin_mem (k / q)
      rw [show π * ((k / q : ℚ) : ℝ) = π * k / q by push_cast; ring] at this
      rw [Complex.ofReal_mul]
      exact mul_mem (by exact_mod_cast rat_mem 2) this
    exact smul_log_mem hc (ofReal_log_mem (by positivity) (mem_A.mp hsa))
  · rw [hg, coef, htpq]
    push_cast
    rw [show (π : ℂ) * (p / q) = π * p / q by ring]
    ring

/-! ### The arithmetic lemma -/

theorem split {r : ℚ} (hr : 0 < r) : ∃ (m : ℕ) (t : ℚ), 0 < t ∧ t ≤ 1 ∧ r = t + m := by
  have hc : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr hr
  refine ⟨⌈r⌉₊ - 1, r - (⌈r⌉₊ - 1 : ℕ), ?_, ?_, by ring⟩
  · have := Nat.ceil_lt_add_one hr.le
    rw [Nat.cast_sub hc, Nat.cast_one]; linarith
  · have := Nat.le_ceil r
    rw [Nat.cast_sub hc, Nat.cast_one]; linarith

/-- The rational part `R(t, m) = ∑_{j<m} 1/(t + j)`. -/
def R (t : ℚ) (m : ℕ) : ℚ := ∑ j ∈ range m, 1 / (t + j)

theorem psi_split {t : ℚ} (ht : 0 < t) (m : ℕ) :
    psi ((t + m : ℚ) : ℝ) = psi t + (R t m : ℝ) := by
  rw [show ((t + m : ℚ) : ℝ) = (t : ℝ) + m by push_cast; ring,
    psi_add_nat (by exact_mod_cast ht), R]
  push_cast; rfl

theorem R_strictMono {t : ℚ} (ht : 0 < t) : StrictMono (R t) := by
  intro m n hmn
  exact sum_lt_sum_of_subset (range_subset_range.mpr hmn.le) (mem_range.mpr hmn)
    (by simp) (by positivity) (fun j _ _ => by positivity)

/-- `cot(πa) = cot(πb)` on `(0, 1]` (with `cot π = 0`) only for `a = b` or `{a, b} = {1, 1/2}`. -/
theorem cot_cases {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b ≤ 1)
    (h : cot (π * a) = cot (π * b)) :
    a = b ∨ (a = 1 ∧ b = 1 / 2) ∨ (a = 1 / 2 ∧ b = 1) := by
  have hz : ∀ c, 0 < c → c < 1 → cot (π * c) = 0 → c = 1 / 2 := by
    intro c hc0 hc1 h0
    have hs : 0 < sin (π * c) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    rw [cot_eq_cos_div_sin, div_eq_zero_iff] at h0
    have hcos : cos (π * c) = cos (π / 2) := by
      rw [cos_pi_div_two]; exact h0.resolve_right hs.ne'
    have := injOn_cos ⟨by positivity, by nlinarith [pi_pos]⟩ ⟨by positivity, by linarith [pi_pos]⟩
      hcos
    field_simp at this; linarith
  have hpi : cot π = 0 := by rw [cot_eq_cos_div_sin, sin_pi, div_zero]
  rcases ha1.eq_or_lt with rfl | ha1
  · rcases hb1.eq_or_lt with rfl | hb1
    · left; rfl
    · right; left; rw [mul_one, hpi] at h; exact ⟨rfl, hz b hb0 hb1 h.symm⟩
  · rcases hb1.eq_or_lt with rfl | hb1
    · right; right; rw [mul_one, hpi] at h; exact ⟨hz a ha0 ha1 h, rfl⟩
    · left
      have sa : 0 < sin (π * a) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
      have sb : 0 < sin (π * b) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
      rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_eq_div_iff sa.ne' sb.ne'] at h
      have h0 : sin (π * b - π * a) = 0 := by rw [sin_sub]; linarith
      have := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])).mp h0
      have : π * (b - a) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h pi_ne_zero
      · linarith

theorem R_one (m : ℕ) : R 1 m = harmonic m := by
  simp only [R, harmonic]
  refine sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem R_half (n : ℕ) : R (1 / 2) n = 2 * ∑ j ∈ range n, (1 : ℚ) / (2 * j + 1) := by
  simp only [R, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  field_simp; ring

/-- **M7 from Baker's theorem**: for distinct positive rationals `r, s`, `exp (ψ r - ψ s)` is
algebraic only for `{r, s} = {1/2, 1}`. -/
theorem digammaLemma (hB : BakerTheorem) : Ties.DigammaLemma := by
  intro r s hr hs hrs halg
  obtain ⟨m, t, ht0, ht1, rfl⟩ := split hr
  obtain ⟨n, u, hu0, hu1, rfl⟩ := split hs
  obtain ⟨x, hx, hxe⟩ := decomp ht0 ht1
  obtain ⟨y, hy, hye⟩ := decomp hu0 hu1
  set α := Real.exp (psi ((t + m : ℚ) : ℝ) - psi ((u + n : ℚ) : ℝ))
  have hα : 0 < α := Real.exp_pos _
  have hαa : IsAlgebraic ℚ (α : ℂ) := by
    have := halg.algebraMap (S := ℝ) (A := ℂ)
    simpa using this
  have hl := ofReal_log_mem hα hαa
  have hlog : Real.log α = psi ((t + m : ℚ) : ℝ) - psi ((u + n : ℚ) : ℝ) := Real.log_exp _
  rw [psi_split ht0, psi_split hu0] at hlog
  set γ' := -Complex.I * (coef t - coef u)
  have hγ' : γ' * (π * Complex.I) = (coef t - coef u) * π := by
    simp only [γ']; ring_nf; rw [Complex.I_sq]; ring
  have key : ((R t m - R u n : ℚ) : ℂ) + (x - y - ((Real.log α : ℝ) : ℂ)) +
      γ' * (π * Complex.I) = 0 := by
    rw [hγ', hlog]; push_cast; rw [hxe, hye]; ring
  obtain ⟨h0, hγ0⟩ := baker_real hB (sub_mem (sub_mem hx hy) hl) (rat_mem _)
    (mul_mem (neg_mem I_mem) (sub_mem (coef_mem t) (coef_mem u))) key
  have hR : R t m = R u n := by
    have : R t m - R u n = 0 := by exact_mod_cast h0
    linarith
  have hc : cot (π * t) = cot (π * u) := by
    have : coef t = coef u := by
      have := mul_eq_zero.mp hγ0
      rcases this with h | h
      · exact absurd (neg_eq_zero.mp h) Complex.I_ne_zero
      · exact sub_eq_zero.mp h
    simp only [coef] at this
    have := Complex.ofReal_injective this
    linarith
  rcases cot_cases (by exact_mod_cast ht0) (by exact_mod_cast ht1) (by exact_mod_cast hu0)
    (by exact_mod_cast hu1) hc with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have htu : t = u := by exact_mod_cast h
    subst htu
    have : m = n := (R_strictMono ht0).injective hR
    exact absurd (by rw [this]) hrs
  · have h1' : t = 1 := by exact_mod_cast h1
    have h2' : u = 1 / 2 := by
      have : ((u : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [h2]; norm_num
      exact_mod_cast this
    subst h1' h2'
    rw [R_one, R_half] at hR
    obtain ⟨rfl, rfl⟩ := Ties.harmonic_eq_odd hR
    right; constructor <;> norm_num
  · have h1' : t = 1 / 2 := by
      have : ((t : ℚ) : ℝ) = ((1 / 2 : ℚ) : ℝ) := by rw [h1]; norm_num
      exact_mod_cast this
    have h2' : u = 1 := by exact_mod_cast h2
    subst h1' h2'
    rw [R_one, R_half] at hR
    obtain ⟨rfl, rfl⟩ := Ties.harmonic_eq_odd hR.symm
    left; constructor <;> norm_num

end CrMle.Baker
