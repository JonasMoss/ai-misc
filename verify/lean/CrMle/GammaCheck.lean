import CrMle.GammaModel
import CrMle.Enclosures

/-!
# The rational Gamma MLE check (claim R4)

`check xs lo hi rateLo rateHi tol` is a computable test on rational data and endpoints, run by
kernel reduction in the certificates of [gamma/](gamma/README.md). Its definitions are the
original prototype's, unchanged. The second half proves what a passing check means:

* `series_bound`, `logPos_bound`, `lg_bound`: the rational logarithm errs by at most `radius`.
* `gap_bound`: `gap a` encloses `G a = log a - ψ(a)`, from `G_shift` and `G_bernoulli`.
* `check_sound`: a passing check proves that the sample has a Gamma MLE and that every MLE has
  shape in `(lo, hi)` and rate in `(rateLo, rateHi)`.
* `const_sound`: a constant positive sample has no MLE.
-/

namespace GammaMLE

-- For 1 <= x <= 2. Tail after 21 terms is below 10^-20.
def series (x : Rat) : Rat :=
  let z := (x-1)/(x+1)
  2*z*((List.range 21).foldr (fun i acc => 1/((2*i+1 : Nat) : Rat) + z*z*acc) (0 : Rat))

def err : Rat := 1/10^20

-- log x for x >= 1; exponent determined by binary lengths.
def logPos (x : Rat) : Rat :=
  let k := x.num.natAbs.log2 - x.den.log2
  let y := x / (2:Rat)^k
  if y < 1 then series (2*y) + ((k:Rat)-1)*series 2
  else series y + (k:Rat)*series 2

def lg (x : Rat) : Rat := if x < 1 then -logPos (1/x) else logPos x

def radius (x : Rat) : Rat :=
  ((x.num.natAbs.log2 + x.den.log2 + 2 : Nat) : Rat)*err

-- Enclose log a - digamma a by shifting to y >= 20.
def gap (a : Rat) : Rat × Rat :=
  let y := a+20
  let t := 1/(y*y)
  let h := 1/(2*y)+t*(1/12+t*(-1/120+t*(1/252+t*(-1/240+t*(1/132-t*691/32760)))))
  let r := a/y
  let v := lg r + ((List.range 20).map fun (i : Nat) => 1/(a+i)).sum + h
  (v-radius r, v+radius r+t^7/12)

def check (xs : List Rat) (lo hi rateLo rateHi tol : Rat) : Bool :=
  let m := xs.sum / xs.length
  let rs := xs.map fun x => m/x
  let d := (rs.map lg).sum / xs.length
  let e := (rs.map radius).sum / xs.length
  decide (xs ≠ [] ∧ xs.all (fun x => decide (0 < x)) = true ∧
    0 < lo ∧ lo < hi ∧ 0 < rateLo ∧ rateLo*m ≤ lo ∧ hi ≤ rateHi*m ∧
    hi-lo ≤ tol ∧ rateHi-rateLo ≤ tol ∧
    d+e < (gap lo).1 ∧ (gap hi).2 < d-e)

/-! ## Soundness of the rational enclosures -/

open Real Finset CrMle CrMle.GammaModel CrMle.Enclosures

theorem fold_eq (z : ℚ) (m n : ℕ) :
    (List.range' m n).foldr (fun i acc => 1 / ((2 * i + 1 : ℕ) : ℚ) + z * z * acc) 0 =
      ∑ k ∈ range n, z ^ (2 * k) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.foldr_cons, ih, Finset.sum_range_succ', mul_sum, add_comm]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      push_cast; ring
    · push_cast; ring

/-- The 21-term atanh series is within `10^-20` of `log x` on `[1, 2]`. -/
theorem series_bound {x : ℚ} (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    |log (x : ℝ) - (series x : ℝ)| ≤ 1 / 10 ^ 20 := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h1
  have hx2 : (x : ℝ) ≤ 2 := by exact_mod_cast h2
  have hs : (series x : ℝ) = ∑ k ∈ range 21,
      2 * (1 / (2 * (k : ℝ) + 1)) * (((x : ℝ) - 1) / ((x : ℝ) + 1)) ^ (2 * k + 1) := by
    simp only [series, List.range_eq_range', fold_eq]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  rw [hs]
  refine (log_atanh (by linarith) 21).trans ?_
  set z := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [abs_of_nonneg hz0]
  have hzz : 8 / 9 ≤ 1 - z ^ 2 := by
    have := mul_le_mul hz1 hz1 hz0 (by norm_num)
    rw [sq]; linarith
  calc 2 * z ^ (2 * 21 + 1) / ((2 * ((21 : ℕ) : ℝ) + 1) * (1 - z ^ 2))
      ≤ 2 * (1 / 3) ^ (2 * 21 + 1) / ((2 * ((21 : ℕ) : ℝ) + 1) * (8 / 9)) := by
        gcongr
    _ ≤ 1 / 10 ^ 20 := by norm_num

theorem num_eq {x : ℚ} (hx : 0 < x) : (x.num.natAbs : ℚ) / x.den = x := by
  have h := Rat.num_div_den x
  rwa [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hx).le]

/-- The integer facts behind the exponent reduction: `x / 2^k` lies in `(1/2, 2)`. -/
theorem reduce_bounds {x : ℚ} (hx : 1 ≤ x) :
    x.den.log2 ≤ x.num.natAbs.log2 ∧
      1 / 2 < x / 2 ^ (x.num.natAbs.log2 - x.den.log2) ∧
      x / 2 ^ (x.num.natAbs.log2 - x.den.log2) < 2 := by
  have hx0 : 0 < x := by linarith
  set N := x.num.natAbs
  set D := x.den
  have hN : N ≠ 0 := by simp [N, (Rat.num_pos.mpr hx0).ne']
  have hD : D ≠ 0 := x.den_nz
  have hN1 := Nat.log2_self_le hN
  have hN2 := Nat.lt_log2_self (n := N)
  have hD1 := Nat.log2_self_le hD
  have hD2 := Nat.lt_log2_self (n := D)
  have hxe := num_eq hx0
  have hDq : (0 : ℚ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  have hND : D ≤ N := by
    have : (D : ℚ) ≤ N := by
      rw [← hxe, le_div_iff₀ hDq] at hx; linarith
    exact_mod_cast this
  set p := N.log2
  set q := D.log2
  have hpq : q ≤ p := by
    by_contra! h
    have : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) h
    omega
  refine ⟨hpq, ?_, ?_⟩
  · -- 2^k D < 2 N
    have hk : 2 ^ (p - q) * 2 ^ (q + 1) = 2 * 2 ^ p := by
      rw [← pow_add, show p - q + (q + 1) = p + 1 by omega, pow_succ, mul_comm]
    have h1 : 2 ^ (p - q) * D < 2 * N := by
      calc 2 ^ (p - q) * D < 2 ^ (p - q) * 2 ^ (q + 1) :=
            Nat.mul_lt_mul_of_pos_left hD2 (by positivity)
        _ = 2 * 2 ^ p := hk
        _ ≤ 2 * N := by omega
    have h1q : (2 : ℚ) ^ (p - q) * D < 2 * N := by exact_mod_cast h1
    rw [← hxe, div_div, lt_div_iff₀ (by positivity)]
    linarith
  · -- N < 2 * 2^k * D
    have hk : 2 * 2 ^ (p - q) * 2 ^ q = 2 ^ (p + 1) := by
      rw [mul_assoc, ← pow_add, show p - q + q = p by omega, pow_succ, mul_comm]
    have h1 : N < 2 * 2 ^ (p - q) * D := by
      calc N < 2 ^ (p + 1) := hN2
        _ = 2 * 2 ^ (p - q) * 2 ^ q := hk.symm
        _ ≤ 2 * 2 ^ (p - q) * D := Nat.mul_le_mul_left _ hD1
    have h1q : (N : ℚ) < 2 * 2 ^ (p - q) * D := by exact_mod_cast h1
    rw [← hxe, div_div, div_lt_iff₀ (by positivity)]
    linarith

/-- `logPos` errs by at most `(log₂ num + 1)` series errors. -/
theorem logPos_bound {x : ℚ} (hx : 1 ≤ x) :
    |log (x : ℝ) - (logPos x : ℝ)| ≤ (x.num.natAbs.log2 + 1 : ℝ) * (1 / 10 ^ 20) := by
  obtain ⟨hpq, hlo, hhi⟩ := reduce_bounds hx
  simp only [logPos]
  set p := x.num.natAbs.log2
  set k := p - x.den.log2 with hk
  have hkp : (k : ℝ) ≤ p := by exact_mod_cast Nat.sub_le _ _
  set y := x / 2 ^ k with hy
  have hy0 : (0 : ℚ) < y := by linarith
  have hy0r : (0 : ℝ) < y := by exact_mod_cast hy0
  have hs2 := series_bound (x := 2) (by norm_num) (by norm_num)
  rw [Rat.cast_ofNat] at hs2
  set s2 := ((series 2 : ℚ) : ℝ)
  have hxy : (x : ℝ) = y * 2 ^ k := by
    rw [hy]; push_cast; field_simp
  have herr : (0 : ℝ) ≤ 1 / 10 ^ 20 := by norm_num
  split_ifs with h
  · -- y < 1, so k ≥ 1
    have hk1 : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, pow_zero, div_one] at hy
      rw [hy] at h; linarith
    have hs := series_bound (x := 2 * y) (by linarith) (by linarith)
    have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hlog : log (x : ℝ) = log ((2 * y : ℚ) : ℝ) + ((k : ℝ) - 1) * log 2 := by
      have e : (x : ℝ) = ((2 * y : ℚ) : ℝ) * 2 ^ (k - 1) := by
        rw [hxy]; push_cast
        rw [show (2 : ℝ) * y * 2 ^ (k - 1) = y * (2 * 2 ^ (k - 1)) by ring, ← pow_succ',
          Nat.sub_add_cancel hk1]
      rw [e, log_mul (by positivity) (by positivity), log_pow, Nat.cast_sub hk1]
      push_cast; ring
    rw [hlog, Rat.cast_add, Rat.cast_mul ((k : ℚ) - 1), Rat.cast_sub, Rat.cast_natCast,
      Rat.cast_one]
    set A := log ((2 * y : ℚ) : ℝ)
    set sA := ((series (2 * y) : ℚ) : ℝ)
    calc |A + ((k : ℝ) - 1) * log 2 - (sA + ((k : ℝ) - 1) * s2)|
        = |(A - sA) + ((k : ℝ) - 1) * (log 2 - s2)| := by congr 1; ring
      _ ≤ |A - sA| + ((k : ℝ) - 1) * |log 2 - s2| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ k - 1)]
      _ ≤ 1 / 10 ^ 20 + ((k : ℝ) - 1) * (1 / 10 ^ 20) := by
          gcongr
      _ ≤ (p + 1 : ℝ) * (1 / 10 ^ 20) := by nlinarith
  · -- 1 ≤ y < 2
    have hs := series_bound (x := y) (not_lt.mp h) hhi.le
    have hlog : log (x : ℝ) = log (y : ℝ) + (k : ℝ) * log 2 := by
      rw [hxy, log_mul hy0r.ne' (by positivity), log_pow]
    rw [hlog, Rat.cast_add, Rat.cast_mul (k : ℚ), Rat.cast_natCast]
    set A := log (y : ℝ)
    set sA := ((series y : ℚ) : ℝ)
    calc |A + (k : ℝ) * log 2 - (sA + (k : ℝ) * s2)|
        = |(A - sA) + (k : ℝ) * (log 2 - s2)| := by congr 1; ring
      _ ≤ |A - sA| + (k : ℝ) * |log 2 - s2| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k)]
      _ ≤ 1 / 10 ^ 20 + (k : ℝ) * (1 / 10 ^ 20) := by gcongr
      _ ≤ (p + 1 : ℝ) * (1 / 10 ^ 20) := by nlinarith

/-- `lg` errs by at most `radius`. -/
theorem lg_bound {x : ℚ} (hx : 0 < x) : |log (x : ℝ) - (lg x : ℝ)| ≤ (radius x : ℝ) := by
  have hrad : (radius x : ℝ) =
      ((x.num.natAbs.log2 + x.den.log2 + 2 : ℕ) : ℝ) * (1 / 10 ^ 20) := by
    simp [radius, err]
  rw [hrad]
  push_cast
  unfold lg
  split_ifs with h
  · -- x < 1: invert
    have hi : 1 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    have hb := logPos_bound hi
    have hnum : (1 / x).num.natAbs = x.den := by
      rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos (Rat.num_pos.mpr hx)]; simp
    rw [hnum] at hb
    have hl : log ((1 / x : ℚ) : ℝ) = -log (x : ℝ) := by push_cast; rw [one_div, log_inv]
    rw [hl] at hb
    rw [Rat.cast_neg]
    have e : log (x : ℝ) - -((logPos (1 / x) : ℚ) : ℝ) =
        -(-log (x : ℝ) - ((logPos (1 / x) : ℚ) : ℝ)) := by ring
    rw [e, abs_neg]
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    have : (0 : ℝ) ≤ x.num.natAbs.log2 := by positivity
    linarith
  · have hb := logPos_bound (not_lt.mp h)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by norm_num))
    have : (0 : ℝ) ≤ x.den.log2 := by positivity
    linarith

theorem list_range_sum (f : ℕ → ℚ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- `gap a` encloses `G a = log a - ψ(a)`. -/
theorem gap_bound {a : ℚ} (ha : 0 < a) :
    ((gap a).1 : ℝ) < G a ∧ G a < ((gap a).2 : ℝ) := by
  have har : (0 : ℝ) < a := by exact_mod_cast ha
  have hy : (16 : ℝ) ≤ (a : ℝ) + 20 := by linarith
  have hr : (0 : ℚ) < a / (a + 20) := by positivity
  have hl := lg_bound hr
  have hshift := G_shift har 20
  have hbern := G_bernoulli hy
  have hsum : (((List.range 20).map fun i : ℕ => 1 / (a + i)).sum : ℝ) =
      ∑ j ∈ range 20, 1 / ((a : ℝ) + j) := by
    rw [list_range_sum]; push_cast; rfl
  have hlr : log ((a / (a + 20) : ℚ) : ℝ) = log (a : ℝ) - log ((a : ℝ) + 20) := by
    push_cast; rw [log_div har.ne' (by linarith)]
  have hh : (((1 / (2 * (a + 20)) + 1 / ((a + 20) * (a + 20)) * (1 / 12 +
      1 / ((a + 20) * (a + 20)) * (-1 / 120 + 1 / ((a + 20) * (a + 20)) * (1 / 252 +
      1 / ((a + 20) * (a + 20)) * (-1 / 240 + 1 / ((a + 20) * (a + 20)) * (1 / 132 -
      1 / ((a + 20) * (a + 20)) * 691 / 32760)))))) : ℚ) : ℝ) = hB (1 / ((a : ℝ) + 20)) := by
    have : (a : ℝ) + 20 ≠ 0 := by linarith
    unfold hB; push_cast; field_simp; ring
  have ht : (((1 / ((a + 20) * (a + 20))) ^ 7 / 12 : ℚ) : ℝ) = (1 / ((a : ℝ) + 20)) ^ 14 / 12 := by
    have : (a : ℝ) + 20 ≠ 0 := by linarith
    push_cast; field_simp
  simp only [Nat.cast_ofNat] at hshift
  simp only [gap]
  push_cast at hsum hh ht hl hlr ⊢
  rw [hlr] at hl
  constructor
  · rw [hshift]
    have := (abs_le.mp hl).1
    have := (abs_le.mp hl).2
    linarith [hbern.1]
  · rw [hshift]
    have := (abs_le.mp hl).2
    linarith [hbern.2]

/-! ## From a passing check to the MLE -/

/-- The sample as a real vector. -/
noncomputable def data (xs : List ℚ) : Fin xs.length → ℝ := fun i => (xs[i.val] : ℝ)

theorem cast_map_sum (l : List ℚ) (f : ℚ → ℚ) :
    (((l.map f).sum : ℚ) : ℝ) = ∑ i : Fin l.length, ((f l[i.val] : ℚ) : ℝ) := by
  rw [Rat.cast_list_sum, List.map_map]
  exact (Fin.sum_univ_fun_getElem l _).symm

/-- Claim R4: if the rational check passes, the sample has a Gamma MLE, and every MLE has
shape in `(lo, hi)` and rate in `(rateLo, rateHi)`. -/
theorem check_sound {xs : List ℚ} {lo hi rl rh tol : ℚ} (h : check xs lo hi rl rh tol = true) :
    (∃ a b, IsMLE (data xs) a b) ∧
      ∀ a b, IsMLE (data xs) a b → (lo : ℝ) < a ∧ a < hi ∧ (rl : ℝ) < b ∧ b < rh := by
  simp only [check, decide_eq_true_eq] at h
  obtain ⟨hne, hall, hlo, hlohi, hrl, hrlm, hhim, -, -, hdlo, hdhi⟩ := h
  set m := xs.sum / xs.length with hmdef
  have hall' : ∀ q ∈ xs, 0 < q := fun q hq => by simpa using List.all_eq_true.mp hall q hq
  have hn : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hx : ∀ i, 0 < data xs i := fun i => by
    unfold data; exact_mod_cast hall' _ (List.getElem_mem _)
  have hnr : (0 : ℝ) < xs.length := by exact_mod_cast hn
  have hmean : mean (data xs) = (m : ℝ) := by
    unfold mean data
    rw [hmdef, Rat.cast_div, Rat.cast_natCast, Rat.cast_list_sum]
    congr 1
    exact Fin.sum_univ_fun_getElem xs (fun q : ℚ => (q : ℝ))
  have hmr : (0 : ℝ) < m := hmean ▸ mean_pos hn hx
  have hm : (0 : ℚ) < m := by exact_mod_cast hmr
  -- the log gap and its rational estimate
  have hgap : GammaModel.gap (data xs) = (∑ i, log ((m : ℝ) / data xs i)) / xs.length := by
    unfold GammaModel.gap meanLog
    rw [hmean]
    have e : ∑ i, log ((m : ℝ) / data xs i) = ∑ i, (log m - log (data xs i)) :=
      sum_congr rfl fun i _ => log_div hmr.ne' (hx i).ne'
    rw [e, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hcast : ∀ i : Fin xs.length, (m : ℝ) / data xs i = ((m / xs[i.val] : ℚ) : ℝ) := by
    intro i; unfold data; push_cast; rfl
  have herr : |∑ i, log ((m : ℝ) / data xs i) - ∑ i : Fin xs.length, ((lg (m / xs[i.val]) : ℚ) : ℝ)| ≤
      ∑ i : Fin xs.length, ((radius (m / xs[i.val]) : ℚ) : ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [hcast]
    exact lg_bound (div_pos hm (hall' _ (List.getElem_mem _)))
  have hD : (((List.map lg (List.map (fun x => m / x) xs)).sum : ℚ) : ℝ) =
      ∑ i : Fin xs.length, ((lg (m / xs[i.val]) : ℚ) : ℝ) := by
    rw [List.map_map, cast_map_sum]; rfl
  have hE : (((List.map radius (List.map (fun x => m / x) xs)).sum : ℚ) : ℝ) =
      ∑ i : Fin xs.length, ((radius (m / xs[i.val]) : ℚ) : ℝ) := by
    rw [List.map_map, cast_map_sum]; rfl
  set g := GammaModel.gap (data xs)
  set Lg := ∑ i, log ((m : ℝ) / data xs i)
  set D := ∑ i : Fin xs.length, ((lg (m / xs[i.val]) : ℚ) : ℝ)
  set E := ∑ i : Fin xs.length, ((radius (m / xs[i.val]) : ℚ) : ℝ)
  have hlo' := (Rat.cast_lt (K := ℝ)).mpr hdlo
  have hhi' := (Rat.cast_lt (K := ℝ)).mpr hdhi
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_natCast, hD, hE] at hlo'
  rw [Rat.cast_sub, Rat.cast_div, Rat.cast_div, Rat.cast_natCast, hD, hE] at hhi'
  have hge : g ≤ D / xs.length + E / xs.length := by
    rw [hgap, ← add_div, div_le_div_iff_of_pos_right hnr]
    linarith [(abs_le.mp herr).2]
  have hle : D / xs.length - E / xs.length ≤ g := by
    rw [hgap, ← sub_div, div_le_div_iff_of_pos_right hnr]
    linarith [(abs_le.mp herr).1]
  -- the shape equation at the endpoints
  have hlor : (0 : ℝ) < lo := by exact_mod_cast hlo
  have hhir : (0 : ℝ) < hi := by exact_mod_cast (hlo.trans hlohi)
  have hGlo : g < G lo := by linarith [(gap_bound hlo).1]
  have hGhi : G hi < g := by linarith [(gap_bound (hlo.trans hlohi)).2]
  have hnc : ∃ i j, data xs i ≠ data xs j := by
    by_contra! hc
    have h0 := gap_eq_zero hn hc
    have := G_pos hhir
    linarith
  refine ⟨?_, fun a b hab => ?_⟩
  · obtain ⟨p, hp, -⟩ := existsUnique_mle hn hx hnc
    exact ⟨p.1, p.2, hp⟩
  obtain ⟨ha, hroot, hb⟩ := (isMLE_iff hn hx hnc).mp hab
  have h1 : (lo : ℝ) < a := (shape_gt_iff ha hroot hlor).mpr hGlo
  have h2 : a < (hi : ℝ) := by
    by_contra! h2
    have := G_strictAntiOn.antitoneOn hhir ha h2
    linarith
  have hrlm' : (rl : ℝ) * m ≤ lo := by exact_mod_cast hrlm
  have hhim' : (hi : ℝ) ≤ rh * m := by exact_mod_cast hhim
  rw [hmean] at hb
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [hb, lt_div_iff₀ hmr]; linarith
  · rw [hb, div_lt_iff₀ hmr]; linarith

/-- The constant-sample certificate: a constant positive sample has no Gamma MLE. -/
theorem const_sound {xs : List ℚ} {k : ℕ} {c : ℚ} (hk : 0 < k)
    (h : xs = List.replicate k c ∧ 0 < c) : ∀ a b, ¬ IsMLE (data xs) a b := by
  obtain ⟨rfl, hc⟩ := h
  have hn : 0 < (List.replicate k c).length := by simpa using hk
  have hx : ∀ i, 0 < data (List.replicate k c) i := fun i => by
    simp only [data, List.getElem_replicate]; exact_mod_cast hc
  exact not_isMLE_of_const hn hx (fun i j => by simp [data])

end GammaMLE

