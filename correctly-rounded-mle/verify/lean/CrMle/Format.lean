import Mathlib

/-!
# Binary formats, round to nearest even, faithful rounding

Only nonnegative reals are rounded: every estimate in this project is
positive, and the rounding of a positive real is +0, a positive finite
value or +∞. Words are the IEEE encodings without the sign bit, read as
natural numbers, so `0 ≤ k ≤ inf`, and the word order is the value order.

The value of a word is defined from its fields, as in IEEE 754 and in
`decode` in `src/common/search.h`. Round to nearest even is defined by
cells between midpoints, and `rne_nearest` and `rne_inf_iff` show that this
is the IEEE rule: nearest value, ties to even significand, overflow to +∞
at and above `2^emax (2 - 2^(-p))`.
-/

namespace CrMle

/-- A binary interchange format: `p` significand bits including the hidden
bit, normal exponents `emin ≤ e ≤ emax`. -/
structure Format where
  p : ℕ
  emin : ℤ
  emax : ℤ
  two_le_p : 2 ≤ p
  emin_le : emin ≤ emax

namespace Format

variable (f : Format)

/-- Words per binade, `2^(p-1)`. -/
def P : ℕ := 2 ^ (f.p - 1)

/-- The encoding of +∞: the first word with an all-ones exponent field. -/
def inf : ℕ := (f.emax - f.emin + 2).toNat * f.P

/-- Biased exponent field of word `k`. -/
def E (k : ℕ) : ℕ := k / f.P

/-- Fraction field of word `k`. -/
def M (k : ℕ) : ℕ := k % f.P

/-- Integer significand, including the hidden bit of normal words. -/
def sig (k : ℕ) : ℕ := f.M k + if f.E k = 0 then 0 else f.P

/-- Spacing above word `k` in units of the least subnormal, `2^(max(E,1)-1)`. -/
def ulp (k : ℕ) : ℕ := 2 ^ (f.E k - 1)

/-- Value of word `k` in units of the least subnormal. -/
def g (k : ℕ) : ℕ := f.sig k * f.ulp k

/-- The least positive subnormal, `2^(emin - p + 1)`. -/
noncomputable def u : ℝ := (2 : ℝ) ^ (f.emin - f.p + 1)

/-- Value of word `k`. At `k = inf` this is `2^(emax+1)` (`val_inf`), where the
next binade would start; it serves only to place the overflow threshold. -/
noncomputable def val (k : ℕ) : ℝ := f.g k * f.u

/-- Midpoint between words `k` and `k + 1`. -/
noncomputable def mid (k : ℕ) : ℝ := (f.val k + f.val (k + 1)) / 2

/-! ### Fields and values -/

theorem P_pos : 0 < f.P := by unfold P; positivity

theorem P_even : Even f.P := by
  unfold P
  exact Nat.even_pow.mpr ⟨even_two, by have := f.two_le_p; omega⟩

theorem u_pos : 0 < f.u := by unfold u; positivity

theorem ulp_pos (k : ℕ) : 0 < f.ulp k := by unfold ulp; positivity

theorem fields (m e : ℕ) (hm : m < f.P) : f.E (m + f.P * e) = e ∧ f.M (m + f.P * e) = m := by
  unfold E M
  constructor
  · rw [Nat.add_mul_div_left _ _ f.P_pos, Nat.div_eq_of_lt hm, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- One step up adds the spacing, also across a binade boundary. -/
theorem g_succ (k : ℕ) : f.g (k + 1) = f.g k + f.ulp k := by
  obtain ⟨m, e, hm, rfl⟩ : ∃ m e, m < f.P ∧ k = m + f.P * e :=
    ⟨k % f.P, k / f.P, Nat.mod_lt _ f.P_pos, (Nat.mod_add_div k f.P).symm⟩
  obtain ⟨hE0, hM0⟩ := f.fields m e hm
  rcases Nat.lt_or_ge (m + 1) f.P with h | h
  · have h1 : m + f.P * e + 1 = (m + 1) + f.P * e := by ring
    obtain ⟨hE1, hM1⟩ := f.fields (m + 1) e h
    simp only [g, sig, ulp, h1, hE1, hM1, hE0, hM0]
    split_ifs <;> ring
  · have hmP : m + 1 = f.P := by omega
    have h1 : m + f.P * e + 1 = 0 + f.P * (e + 1) := by rw [← hmP]; ring
    obtain ⟨hE1, hM1⟩ := f.fields 0 (e + 1) f.P_pos
    simp only [g, sig, ulp, h1, hE1, hM1, hE0, hM0]
    rcases e with _ | e
    · simp; omega
    · simp only [Nat.add_sub_cancel, add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
        zero_add, pow_succ]
      rw [← hmP]; ring

theorem g_strictMono : StrictMono f.g :=
  strictMono_nat_of_lt_succ fun k => by rw [g_succ]; have := f.ulp_pos k; omega

theorem val_strictMono : StrictMono f.val := fun a b h => by
  unfold val
  exact mul_lt_mul_of_pos_right (by exact_mod_cast f.g_strictMono h) f.u_pos

theorem val_zero : f.val 0 = 0 := by simp [val, g, sig, M, E]

theorem val_nonneg (k : ℕ) : 0 ≤ f.val k := by
  rw [← f.val_zero]; exact f.val_strictMono.monotone (Nat.zero_le k)

theorem val_lt_mid (k : ℕ) : f.val k < f.mid k := by
  have := f.val_strictMono (Nat.lt_succ_self k); unfold mid; linarith

theorem mid_lt_val (k : ℕ) : f.mid k < f.val (k + 1) := by
  have := f.val_strictMono (Nat.lt_succ_self k); unfold mid; linarith

theorem mid_pos (k : ℕ) : 0 < f.mid k := lt_of_le_of_lt (f.val_nonneg k) (f.val_lt_mid k)

theorem mid_strictMono : StrictMono f.mid := fun a b h =>
  calc f.mid a < f.val (a + 1) := f.mid_lt_val a
    _ ≤ f.val b := f.val_strictMono.monotone h
    _ < f.mid b := f.val_lt_mid b

theorem mid_le_iff {a b : ℕ} : f.mid a ≤ f.mid b ↔ a ≤ b := f.mid_strictMono.le_iff_le

/-- Words and midpoints interleave: `mid (k-1) < val k < mid k`. -/
theorem mid_pred_lt_val {k : ℕ} (hk : k ≠ 0) : f.mid (k - 1) < f.val k := by
  have := f.mid_lt_val (k - 1); rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] at this

/-! ### The formulas of `decode` -/

/-- Exponent of the spacing above word `k`. -/
def expo (k : ℕ) : ℤ := (max (f.E k) 1 : ℕ) + f.emin - f.p

theorem spacing (k : ℕ) : (f.ulp k : ℝ) * f.u = 2 ^ f.expo k := by
  unfold ulp u expo
  have h2 : ((2 ^ (f.E k - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((f.E k - 1 : ℕ) : ℤ) := by
    rw [zpow_natCast]; push_cast; rfl
  rw [h2, ← zpow_add₀ two_ne_zero]
  congr 1
  rcases Nat.eq_zero_or_pos (f.E k) with h | h
  · simp [h]; ring
  · rw [max_eq_left (h : 1 ≤ f.E k), Nat.cast_sub (h : 1 ≤ f.E k)]; push_cast; ring

/-- `decode(x, k, f, 0)`: the value is `sig · 2^expo`. -/
theorem decode_val (k : ℕ) : f.val k = f.sig k * 2 ^ f.expo k := by
  rw [← f.spacing]; unfold val g; push_cast; ring

/-- `decode(x, k, f, 1)`: the midpoint above is `(2 sig + 1) · 2^(expo - 1)`. -/
theorem decode_mid (k : ℕ) : f.mid k = (2 * f.sig k + 1) * 2 ^ (f.expo k - 1) := by
  have h2 : (2 : ℝ) ^ (f.expo k - 1) = 2 ^ f.expo k / 2 := by
    rw [zpow_sub₀ two_ne_zero, zpow_one]
  rw [h2, ← f.spacing]; unfold mid val; rw [g_succ]; unfold g; push_cast; ring

theorem sig_lt (k : ℕ) : f.sig k < 2 * f.P := by
  have := Nat.mod_lt k f.P_pos; unfold sig M; split_ifs <;> omega

/-- The odd integer in `decode_mid` has at most `p + 1` bits, so every value
and midpoint is exact in MPFR at any precision of at least `p + 1` bits. -/
theorem mid_bits (k : ℕ) : 2 * f.sig k + 1 < 2 ^ (f.p + 1) := by
  have h4 : 2 ^ (f.p + 1) = 4 * f.P := by
    unfold P; rw [show f.p + 1 = f.p - 1 + 2 by have := f.two_le_p; omega, pow_add]; ring
  have := f.sig_lt k; omega

/-- The parity of a word is the parity of its significand, so ties to even
can be decided on the word. -/
theorem even_iff_sig (k : ℕ) : Even k ↔ Even (f.sig k) := by
  obtain ⟨c, hc⟩ := f.P_even
  have h2 : 2 ∣ f.P := ⟨c, by omega⟩
  have hk : k % f.P % 2 = k % 2 := Nat.mod_mod_of_dvd k h2
  have hP : f.P % 2 = 0 := by omega
  unfold sig M
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- The overflow word, as a value, is `2^(emax+1)`. -/
theorem val_inf : f.val f.inf = 2 ^ (f.emax + 1) := by
  have he : 1 ≤ (f.emax - f.emin + 2).toNat := by have := f.emin_le; omega
  have hk : f.inf = 0 + f.P * (f.emax - f.emin + 2).toNat := by unfold inf; ring
  obtain ⟨hE, hM⟩ := f.fields 0 (f.emax - f.emin + 2).toNat f.P_pos
  have hne : (f.emax - f.emin + 2).toNat ≠ 0 := by omega
  rw [decode_val, hk]
  unfold sig expo
  rw [hE, hM]
  simp only [hne, ↓reduceIte, zero_add, max_eq_left he]
  unfold P
  have h2 : ((2 ^ (f.p - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((f.p - 1 : ℕ) : ℤ) := by
    rw [zpow_natCast]; push_cast; rfl
  rw [h2, ← zpow_add₀ two_ne_zero]
  congr 1
  rw [Nat.cast_sub (by have := f.two_le_p; omega), Int.toNat_of_nonneg (by have := f.emin_le; omega)]
  push_cast; ring

theorem inf_even : Even f.inf := by unfold inf; exact f.P_even.mul_left _

theorem inf_pos : 0 < f.inf := by
  unfold inf
  have := f.emin_le
  exact Nat.mul_pos (by omega) f.P_pos

/-! ### Rounding -/

/-- `k` is the IEEE round-to-nearest-even result for `x ≥ 0`: `x` lies in the
cell between the midpoints below and above `k`, and a midpoint itself goes to
the even word. Word 0 has no lower midpoint and `inf` no upper one. -/
def IsRNE (x : ℝ) (k : ℕ) : Prop :=
  k ≤ f.inf ∧
  (k = 0 ∨ f.mid (k - 1) < x ∨ (x = f.mid (k - 1) ∧ Even k)) ∧
  (k = f.inf ∨ x < f.mid k ∨ (x = f.mid k ∧ Even k))

/-- `k` is a faithful rounding of `x ≥ 0`: no representable value lies
strictly between `x` and `val k`. Equivalently `k` is the rounding of `x`
downward or upward, with +∞ the upward rounding above the largest finite
value. -/
def Faithful (x : ℝ) (k : ℕ) : Prop :=
  k ≤ f.inf ∧ (k = 0 ∨ f.val (k - 1) < x) ∧ (f.inf ≤ k + 1 ∨ x < f.val (k + 1))

theorem rne_unique {x : ℝ} {k l : ℕ} (hk : f.IsRNE x k) (hl : f.IsRNE x l) : k = l := by
  suffices ∀ {k l}, f.IsRNE x k → f.IsRNE x l → ¬ k < l by
    rcases lt_trichotomy k l with h | h | h
    · exact absurd h (this hk hl)
    · exact h
    · exact absurd h (this hl hk)
  intro k l hk hl hkl
  obtain ⟨hkinf, -, hk2⟩ := hk
  obtain ⟨hlinf, hl1, -⟩ := hl
  have hm : f.mid k ≤ f.mid (l - 1) := (f.mid_le_iff).mpr (by omega)
  rcases hk2 with h | h | ⟨hx, hev⟩
  · omega
  · rcases hl1 with h' | h' | ⟨hx', _⟩ <;> [omega; linarith; linarith]
  · rcases hl1 with h' | h' | ⟨hx', hev'⟩
    · omega
    · linarith
    · have : l - 1 = k := f.mid_strictMono.injective (by linarith)
      have : l = k + 1 := by omega
      subst this
      exact Nat.not_even_iff_odd.mpr hev.add_one hev'

theorem rne_exists (x : ℝ) : ∃ k, f.IsRNE x k := by
  classical
  let Q : ℕ → Prop := fun n => n = f.inf ∨ x < f.mid n ∨ (x = f.mid n ∧ Even n)
  have hQ : ∃ n, Q n := ⟨f.inf, Or.inl rfl⟩
  refine ⟨Nat.find hQ, ?_, ?_, Nat.find_spec hQ⟩
  · exact Nat.find_min' hQ (Or.inl rfl)
  · rcases Nat.eq_zero_or_pos (Nat.find hQ) with h | h
    · exact Or.inl h
    · have hnot := Nat.find_min hQ (show Nat.find hQ - 1 < Nat.find hQ by omega)
      simp only [Q, not_or, not_and, not_lt] at hnot
      obtain ⟨-, hle, hodd⟩ := hnot
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr (Or.inl hlt)
      · refine Or.inr (Or.inr ⟨heq.symm, ?_⟩)
        have := hodd heq.symm
        rw [Nat.not_even_iff_odd] at this
        have e : Nat.find hQ = Nat.find hQ - 1 + 1 := by omega
        rw [e]; exact this.add_one

/-- Every `x` has exactly one round-to-nearest-even word. -/
theorem rne_existsUnique (x : ℝ) : ∃! k, f.IsRNE x k :=
  let ⟨k, hk⟩ := f.rne_exists x
  ⟨k, hk, fun _ hl => f.rne_unique hl hk⟩

/-- A finite round-to-nearest-even word is a nearest finite value. -/
theorem rne_nearest {x : ℝ} {k : ℕ} (hk : f.IsRNE x k) (hfin : k < f.inf)
    (j : ℕ) : |x - f.val k| ≤ |x - f.val j| := by
  obtain ⟨-, lo, hi⟩ := hk
  have hhi : x ≤ f.mid k := by
    rcases hi with h | h | ⟨h, -⟩ <;> [omega; exact h.le; exact h.le]
  rcases lt_trichotomy j k with hj | rfl | hj
  · -- j < k, so k ≠ 0 and x ≥ mid (k - 1) ≥ mid j
    have hlo : f.mid (k - 1) ≤ x := by
      rcases lo with h | h | ⟨h, -⟩ <;> [omega; exact h.le; exact h.ge]
    have h1 : f.val j ≤ f.val (k - 1) := f.val_strictMono.monotone (by omega)
    have h2 : f.val (k - 1 + 1) = f.val k := by rw [Nat.sub_add_cancel (by omega)]
    have h3 : f.mid (k - 1) = (f.val (k - 1) + f.val k) / 2 := by unfold mid; rw [h2]
    have h4 := f.val_strictMono (show k - 1 < k by omega)
    rw [abs_le]
    constructor
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · exact le_rfl
  · have h1 : f.val (k + 1) ≤ f.val j := f.val_strictMono.monotone hj
    have h4 := f.val_strictMono (Nat.lt_succ_self k)
    unfold mid at hhi
    rw [abs_le]
    constructor
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith

/-- Overflow: `x` rounds to +∞ exactly when `x ≥ mid (inf - 1)`, the
midpoint between the largest finite value and `2^(emax+1)` (`val_inf`). -/
theorem rne_inf_iff {x : ℝ} : f.IsRNE x f.inf ↔ f.mid (f.inf - 1) ≤ x := by
  have hpos := f.inf_pos
  constructor
  · rintro ⟨-, h | h | ⟨h, -⟩, -⟩ <;> [omega; exact h.le; exact h.ge]
  · intro h
    refine ⟨le_rfl, ?_, Or.inl rfl⟩
    rcases h.lt_or_eq with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h.symm, f.inf_even⟩)

/-- A nearest word is faithful. -/
theorem faithful_of_rne {x : ℝ} {k : ℕ} (hk : f.IsRNE x k) : f.Faithful x k := by
  obtain ⟨hinf, lo, hi⟩ := hk
  refine ⟨hinf, ?_, ?_⟩
  · rcases lo with h | h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ((f.val_lt_mid _).trans h)
    · exact Or.inr (h ▸ f.val_lt_mid _)
  · rcases hi with h | h | ⟨h, -⟩
    · exact Or.inl (by omega)
    · exact Or.inr (h.trans (f.mid_lt_val k))
    · exact Or.inr (h ▸ f.mid_lt_val k)

/-! ### Certificates -/

/-- Strict signs of a strictly decreasing residual at the midpoints around
word `k` certify that its positive root rounds to `k`. -/
theorem rne_of_signs {r : ℝ → ℝ} {x : ℝ} {k : ℕ} (hr : StrictAntiOn r (Set.Ioi 0))
    (hx : 0 < x) (hroot : r x = 0) (hk : k ≤ f.inf)
    (lo : k = 0 ∨ 0 < r (f.mid (k - 1))) (hi : k = f.inf ∨ r (f.mid k) < 0) :
    f.IsRNE x k := by
  refine ⟨hk, ?_, ?_⟩
  · rcases lo with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      by_contra hle; rw [not_lt] at hle
      have : r (f.mid (k - 1)) ≤ r x :=
        hr.antitoneOn hx (show f.mid (k - 1) ∈ Set.Ioi 0 from f.mid_pos _) hle
      linarith
  · rcases hi with h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ?_)
      by_contra hle; rw [not_lt] at hle
      have : r x ≤ r (f.mid k) :=
        hr.antitoneOn (show f.mid k ∈ Set.Ioi 0 from f.mid_pos _) hx hle
      linarith

/-- Strict signs at two adjacent words certify that both are faithful. -/
theorem faithful_of_signs {r : ℝ → ℝ} {x : ℝ} {j : ℕ} (hr : StrictAntiOn r (Set.Ioi 0))
    (hx : 0 < x) (hroot : r x = 0) (hj : j < f.inf)
    (lo : j = 0 ∨ 0 < r (f.val j)) (hi : f.inf ≤ j + 1 ∨ r (f.val (j + 1)) < 0) :
    f.Faithful x j ∧ f.Faithful x (j + 1) := by
  have hlo : j = 0 ∨ f.val j < x := by
    rcases lo with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra hle; rw [not_lt] at hle
      rcases (f.val_nonneg j).lt_or_eq with hv | hv
      · have : r (f.val j) ≤ r x :=
          hr.antitoneOn hx (show f.val j ∈ Set.Ioi 0 from hv) hle
        linarith
      · linarith
  have hhi : f.inf ≤ j + 1 ∨ x < f.val (j + 1) := by
    rcases hi with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      by_contra hle; rw [not_lt] at hle
      have hv : 0 < f.val (j + 1) := lt_of_le_of_lt (f.val_nonneg j) (f.val_strictMono (Nat.lt_succ_self j))
      have : r x ≤ r (f.val (j + 1)) :=
        hr.antitoneOn (show f.val (j + 1) ∈ Set.Ioi 0 from hv) hx hle
      linarith
  have hvx : j = 0 ∨ f.val (j - 1) < x := by
    rcases hlo with h | h
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ((f.val_strictMono (show j - 1 < j by omega)).trans h)
  refine ⟨⟨hj.le, hvx, hhi⟩, ⟨hj, ?_, ?_⟩⟩
  · rcases hlo with h | h
    · subst h; exact Or.inr (by rw [f.val_zero]; exact hx)
    · exact Or.inr (by simpa using h)
  · rcases hhi with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (h.trans (f.val_strictMono (Nat.lt_succ_self _)))

end Format

/-! ### The three formats -/

def binary16 : Format := ⟨11, -14, 15, by norm_num, by norm_num⟩
def binary32 : Format := ⟨24, -126, 127, by norm_num, by norm_num⟩
def binary64 : Format := ⟨53, -1022, 1023, by norm_num, by norm_num⟩

/-- The encodings of +∞ agree with `ieee()` in `src/common/ieee.h`. -/
example : binary16.inf = 0x7c00 := by decide
example : binary32.inf = 0x7f800000 := by decide
example : binary64.inf = 0x7ff0000000000000 := by decide

end CrMle
