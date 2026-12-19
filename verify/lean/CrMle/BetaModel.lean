import CrMle.BetaInt
import CrMle.GammaModel

/-!
# The Beta model: concavity, MLE, rectangle certificate and sign tests

Observations `x : Fin n → ℝ` in `(0, 1)`, `n ≥ 1`. With `L` and `M` the sample means
of `log x` and `log (1 - x)`, the log likelihood is `n · ell L M a b`, where

    ell L M a b = (a - 1) L + (b - 1) M - log B(a, b)

and its partial derivatives are the scores

    F L a b = psi (a + b) - psi a + L,    H M a b = psi (a + b) - psi b + M.

Everything about `ell` holds for arbitrary reals `L`, `M`; only existence needs
`exp L + exp M < 1`, which nonconstant data give by strict AM–GM (`expL_add_expM_lt`).

* `ell_strictConcaveOn`: `ell` is strictly concave on `(0, ∞)²` (from `B_mid_sq_lt`,
  log-convexity of `B`, and a midpoint-to-chord lemma). No trigamma is used.
* `ell_le_grad`: the gradient inequality.
* `isMax_iff`: a positive pair maximizes `ell` iff both scores vanish; `isMax_unique`.
* `exists_isMax_of_rect`: if both scores are positive at a lower-left corner and
  negative at an upper-right corner, a maximizer exists strictly inside.
* `exists_isMax`: such corners exist when `exp L + exp M < 1`.
* `alpha_gt`, `alpha_lt`, `beta_gt`, `beta_lt`: the coordinate sign tests of the
  fallback. If both scores are positive at `(s, y)` then the MLE `α` exceeds `s` and
  `β` exceeds `y`; both negative, the reverse. `mle_mem_rect` is the rectangle
  certificate.
* For data: `isMLE_iff`, `existsUnique_mle` (claim M3), `loglik_strictConcaveOn`,
  `mle_mem_rect` and `rne_of_rect` (M4), and `locate_alpha`, `locate_beta` (M5): an oracle that answers
  `+` only after seeing both scores positive at some trial point, and `-` only after
  seeing both negative, drives `locate` to the nearest-even (or faithful) word.
-/

open Real Set Filter Topology

namespace CrMle.BetaModel

open CrMle.Beta (B B_pos B_mid_sq_lt log_B)

/-! ### A continuous midpoint-convex function lies below its chord -/

theorem nonpos_of_midpoint {φ : ℝ → ℝ} (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 ≤ 0)
    (h1 : φ 1 ≤ 0)
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ ((s + t) / 2) ≤ (φ s + φ t) / 2) :
    ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ 0 := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨s0, hs0, hpos⟩ := hcon
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hM : 0 < φ m := lt_of_lt_of_le hpos (hmax hs0)
  set S := Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ m}
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hSb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  have ht1 : sInf S ∈ S := hSc.csInf_mem ⟨m, hm, rfl⟩ hSb
  set t1 := sInf S
  have hφt1 : φ t1 = φ m := ht1.2
  have hpos1 : 0 < t1 := by
    rcases (ht1.1.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at hφt1; linarith
  have hlt1 : t1 < 1 := by
    rcases (ht1.1.2).lt_or_eq with h | h
    · exact h
    · rw [h] at hφt1; linarith
  set δ := min t1 (1 - t1)
  have hδ : 0 < δ := lt_min hpos1 (by linarith)
  have hd1 : δ ≤ t1 := min_le_left _ _
  have hd2 : δ ≤ 1 - t1 := min_le_right _ _
  have hin1 : t1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hin2 : t1 + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlo : φ (t1 - δ) < φ m := by
    refine lt_of_le_of_ne (hmax hin1) fun heq => ?_
    have : t1 ≤ t1 - δ := csInf_le hSb ⟨hin1, heq⟩
    linarith
  have hhi : φ (t1 + δ) ≤ φ m := hmax hin2
  have := hmid _ hin1 _ hin2
  rw [show (t1 - δ + (t1 + δ)) / 2 = t1 by ring, hφt1] at this
  linarith

/-- A derivative at a one-sided maximum. -/
theorem deriv_nonpos_of_right {g : ℝ → ℝ} {d x0 c : ℝ} (hd : HasDerivAt g d x0) (hc : x0 < c)
    (hmax : ∀ t ∈ Ioo x0 c, g t ≤ g x0) : d ≤ 0 := by
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < c - x0)] with t ht
  have := hmax (x0 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (by linarith)

theorem deriv_nonneg_of_left {g : ℝ → ℝ} {d x0 c : ℝ} (hd : HasDerivAt g d x0) (hc : c < x0)
    (hmax : ∀ t ∈ Ioo c x0, g t ≤ g x0) : 0 ≤ d := by
  refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith : c - x0 < 0)] with t ht
  have := hmax (x0 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.2.le) (by linarith)

/-! ### The per-observation log likelihood and its scores -/

section
variable (L M : ℝ)

noncomputable def logB (a b : ℝ) : ℝ := log (Gamma a) + log (Gamma b) - log (Gamma (a + b))

/-- Mean log likelihood: `(a - 1) L + (b - 1) M - log B(a, b)`. -/
noncomputable def ell (a b : ℝ) : ℝ := (a - 1) * L + (b - 1) * M - logB a b

/-- The score in the first shape. -/
noncomputable def F (a b : ℝ) : ℝ := psi (a + b) - psi a + L

/-- The score in the second shape. -/
noncomputable def H (a b : ℝ) : ℝ := psi (a + b) - psi b + M

/-- `(a, b)` maximizes `ell` over `(0, ∞)²`. -/
def IsMax (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ a' b', 0 < a' → 0 < b' → ell L M a' b' ≤ ell L M a b

theorem logB_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : logB a b = log (B a b) :=
  (log_B ha hb).symm

theorem hasDerivAt_line {a b u v s : ℝ} (h1 : 0 < a + s * u) (h2 : 0 < b + s * v) :
    HasDerivAt (fun s => ell L M (a + s * u) (b + s * v))
      (u * F L (a + s * u) (b + s * v) + v * H M (a + s * u) (b + s * v)) s := by
  have lin1 : HasDerivAt (fun s => a + s * u) u s := by
    simpa using ((hasDerivAt_id s).mul_const u).const_add a
  have lin2 : HasDerivAt (fun s => b + s * v) v s := by
    simpa using ((hasDerivAt_id s).mul_const v).const_add b
  have lin3 : HasDerivAt (fun s => a + s * u + (b + s * v)) (u + v) s := lin1.add lin2
  have g1 := (logGamma_hasDerivAt h1).comp s lin1
  have g2 := (logGamma_hasDerivAt h2).comp s lin2
  have g3 := (logGamma_hasDerivAt (add_pos h1 h2)).comp s lin3
  have := (((lin1.sub_const 1).mul_const L).add ((lin2.sub_const 1).mul_const M)).sub
    ((g1.add g2).sub g3)
  convert this using 1
  · funext t; simp only [ell, logB, Pi.add_apply, Pi.sub_apply, Function.comp_apply]
  · simp only [F, H]; ring

theorem ell_mid_lt {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hne : (a, b) ≠ (a', b')) :
    (ell L M a b + ell L M a' b') / 2 < ell L M ((a + a') / 2) ((b + b') / 2) := by
  have h := B_mid_sq_lt ha hb ha' hb' hne
  have hm := B_pos (a := (a + a') / 2) (b := (b + b') / 2) (by positivity) (by positivity)
  have hl := log_lt_log (by positivity) h
  rw [log_pow, log_mul (B_pos ha hb).ne' (B_pos ha' hb').ne'] at hl
  simp only [ell, logB_eq ha hb, logB_eq ha' hb',
    logB_eq (a := (a + a') / 2) (b := (b + b') / 2) (by positivity) (by positivity)]
  push_cast at hl
  linarith

theorem ell_mid_le {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    (ell L M a b + ell L M a' b') / 2 ≤ ell L M ((a + a') / 2) ((b + b') / 2) := by
  by_cases hne : (a, b) = (a', b')
  · simp only [Prod.mk.injEq] at hne
    obtain ⟨rfl, rfl⟩ := hne
    rw [show (a + a) / 2 = a by ring, show (b + b) / 2 = b by ring]; linarith
  · exact (ell_mid_lt L M ha hb ha' hb' hne).le

theorem seg_pos {a a' s : ℝ} (ha : 0 < a) (ha' : 0 < a') (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < a + s * (a' - a) := by
  have hmin : 0 < min a a' := lt_min ha ha'
  have e1 := mul_le_mul_of_nonneg_left (min_le_left a a') (by linarith [hs.2] : (0:ℝ) ≤ 1 - s)
  have e2 := mul_le_mul_of_nonneg_left (min_le_right a a') hs.1
  nlinarith

/-- Concavity along a segment: `ell` lies above its chords. -/
theorem ell_seg {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) * ell L M a b + s * ell L M a' b' ≤
      ell L M (a + s * (a' - a)) (b + s * (b' - b)) := by
  set φ : ℝ → ℝ := fun s => (1 - s) * ell L M a b + s * ell L M a' b' -
    ell L M (a + s * (a' - a)) (b + s * (b' - b))
  have hc : ContinuousOn φ (Icc 0 1) := fun s hs => by
    have := (hasDerivAt_line L M (seg_pos ha ha' hs) (seg_pos hb hb' hs)).continuousAt
    apply ContinuousAt.continuousWithinAt
    simp only [φ]
    fun_prop
  have key := nonpos_of_midpoint hc (by simp [φ]) (by simp [φ]) (fun s hs t ht => ?_) s hs
  · simp only [φ] at key; linarith
  · have := ell_mid_le L M (seg_pos ha ha' hs) (seg_pos hb hb' hs) (seg_pos ha ha' ht)
      (seg_pos hb hb' ht)
    simp only [φ]
    rw [show a + (s + t) / 2 * (a' - a) = (a + s * (a' - a) + (a + t * (a' - a))) / 2 by ring,
      show b + (s + t) / 2 * (b' - b) = (b + s * (b' - b) + (b + t * (b' - b))) / 2 by ring]
    linarith

/-- The gradient inequality of a concave function. -/
theorem ell_le_grad {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') :
    ell L M a' b' ≤ ell L M a b + (a' - a) * F L a b + (b' - b) * H M a b := by
  have hd := hasDerivAt_line L M (a := a) (b := b) (u := a' - a) (v := b' - b) (s := 0)
    (by simpa using ha) (by simpa using hb)
  simp only [zero_mul, add_zero] at hd
  have : ell L M a' b' - ell L M a b ≤ (a' - a) * F L a b + (b' - b) * H M a b := by
    refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hs := ell_seg L M ha hb ha' hb' (s := t) ⟨ht.1.le, ht.2.le⟩
    simp only [smul_eq_mul, zero_add, zero_mul, add_zero]
    rw [le_inv_mul_iff₀ ht.1]
    nlinarith
  linarith

theorem ell_strictConcaveOn :
    StrictConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => ell L M p.1 p.2) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ hne s t hs ht hst
  simp only [mem_Ioi] at ha hb ha' hb'
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  have hmid := ell_mid_lt L M ha hb ha' hb' hne
  set ma := (a + a') / 2
  set mb := (b + b') / 2
  have hma : 0 < ma := by positivity
  have hmb : 0 < mb := by positivity
  rcases le_total t (1 / 2) with h | h
  · -- `(s a + t a', ...)` lies on the segment from `(a, b)` to the midpoint
    have hseg := ell_seg L M ha hb hma hmb (s := 2 * t) ⟨by linarith, by linarith⟩
    have hs' : s = 1 - t := by linarith
    rw [show a + 2 * t * (ma - a) = s * a + t * a' by simp only [ma]; rw [hs']; ring,
      show b + 2 * t * (mb - b) = s * b + t * b' by simp only [mb]; rw [hs']; ring] at hseg
    have := mul_lt_mul_of_pos_left hmid ht
    rw [hs'] at hseg ⊢
    nlinarith
  · have hseg := ell_seg L M ha' hb' hma hmb (s := 2 * s) ⟨by linarith, by linarith⟩
    have ht' : t = 1 - s := by linarith
    rw [show a' + 2 * s * (ma - a') = s * a + t * a' by simp only [ma]; rw [ht']; ring,
      show b' + 2 * s * (mb - b') = s * b + t * b' by simp only [mb]; rw [ht']; ring] at hseg
    have := mul_lt_mul_of_pos_left hmid hs
    rw [ht'] at hseg ⊢
    nlinarith

theorem isMax_unique {a b a' b' : ℝ} (h : IsMax L M a b) (h' : IsMax L M a' b') :
    a = a' ∧ b = b' := by
  by_contra hne
  have hne' : (a, b) ≠ (a', b') := fun e => hne (Prod.mk.injEq _ _ _ _ ▸ e)
  have := ell_mid_lt L M h.1 h.2.1 h'.1 h'.2.1 hne'
  have h1 := h.2.2 _ _ (by linarith [h.1, h'.1] : 0 < (a + a') / 2)
    (by linarith [h.2.1, h'.2.1] : 0 < (b + b') / 2)
  have h2 := h'.2.2 a b h.1 h.2.1
  linarith

theorem isMax_iff {a b : ℝ} :
    IsMax L M a b ↔ 0 < a ∧ 0 < b ∧ F L a b = 0 ∧ H M a b = 0 := by
  constructor
  · rintro ⟨ha, hb, hmax⟩
    refine ⟨ha, hb, ?_, ?_⟩
    · have hd := hasDerivAt_line L M (a := 0) (b := b) (u := 1) (v := 0) (s := a)
        (by simpa using ha) (by simpa using hb)
      simp only [zero_add, mul_one, mul_zero, add_zero, one_mul, zero_mul] at hd
      refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
      filter_upwards [Ioi_mem_nhds ha] with t ht using hmax t b ht hb
    · have hd := hasDerivAt_line L M (a := a) (b := 0) (u := 0) (v := 1) (s := b)
        (by simpa using ha) (by simpa using hb)
      simp only [zero_add, mul_one, mul_zero, add_zero, one_mul, zero_mul] at hd
      refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
      filter_upwards [Ioi_mem_nhds hb] with t ht using hmax a t ha ht
  · rintro ⟨ha, hb, hF, hH⟩
    refine ⟨ha, hb, fun a' b' ha' hb' => ?_⟩
    have := ell_le_grad L M ha hb ha' hb'
    rw [hF, hH] at this
    linarith

/-! ### Monotonicity of the scores -/

theorem F_mono_b {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hbb : b < b') :
    F L a b < F L a b' := by
  have := psi_strictMonoOn (mem_Ioi.mpr (by positivity : 0 < a + b))
    (mem_Ioi.mpr (by linarith : 0 < a + b')) (by linarith : a + b < a + b')
  simp only [F]; linarith

theorem H_mono_a {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (haa : a < a') :
    H M a b < H M a' b := by
  have := psi_strictMonoOn (mem_Ioi.mpr (by positivity : 0 < a + b))
    (mem_Ioi.mpr (by linarith : 0 < a' + b)) (by linarith : a + b < a' + b)
  simp only [H]; linarith

theorem F_anti_a {a a' b : ℝ} (ha : 0 < a) (hb : 0 < b) (haa : a ≤ a') :
    F L a' b ≤ F L a b := by
  have := psi_incr_anti ha haa hb.le
  simp only [F]; linarith

theorem H_anti_b {a b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hbb : b ≤ b') :
    H M a b' ≤ H M a b := by
  have := psi_incr_anti hb hbb ha.le
  simp only [H]; rw [add_comm a b', add_comm a b]; linarith

/-! ### Sign tests and the rectangle certificate -/

section
variable {L M} {α β : ℝ} (hmax : IsMax L M α β)
include hmax

theorem alpha_gt {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (hF : 0 < F L s y) (hH : 0 < H M s y) :
    s < α := by
  obtain ⟨ha, hb, hF0, hH0⟩ := (isMax_iff L M).mp hmax
  by_contra hle
  rw [not_lt] at hle
  rcases le_or_gt β y with hby | hby
  · have hg := ell_le_grad L M hs hy ha hb
    have := hmax.2.2 s y hs hy
    have hsy : IsMax L M s y := ⟨hs, hy, fun a' b' ha' hb' => by
      linarith [hmax.2.2 a' b' ha' hb', mul_nonpos_of_nonpos_of_nonneg (by linarith : α - s ≤ 0)
        hF.le, mul_nonpos_of_nonpos_of_nonneg (by linarith : β - y ≤ 0) hH.le]⟩
    obtain ⟨rfl, rfl⟩ := isMax_unique L M hmax hsy
    linarith
  · have h1 := F_anti_a L ha hb hle
    have h2 := F_mono_b L hs hy hby
    linarith

theorem alpha_lt {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (hF : F L s y < 0) (hH : H M s y < 0) :
    α < s := by
  obtain ⟨ha, hb, hF0, hH0⟩ := (isMax_iff L M).mp hmax
  by_contra hle
  rw [not_lt] at hle
  rcases le_or_gt y β with hby | hby
  · have hg := ell_le_grad L M hs hy ha hb
    have hsy : IsMax L M s y := ⟨hs, hy, fun a' b' ha' hb' => by
      linarith [hmax.2.2 a' b' ha' hb', mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ α - s)
        hF.le, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ β - y) hH.le]⟩
    obtain ⟨rfl, rfl⟩ := isMax_unique L M hmax hsy
    linarith
  · have h1 := F_anti_a L hs hb hle
    have h2 := F_mono_b L hs hb hby
    linarith

theorem beta_gt {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (hF : 0 < F L s y) (hH : 0 < H M s y) :
    y < β := by
  obtain ⟨ha, hb, hF0, hH0⟩ := (isMax_iff L M).mp hmax
  by_contra hle
  rw [not_lt] at hle
  rcases le_or_gt α s with has | has
  · have hg := ell_le_grad L M hs hy ha hb
    have hsy : IsMax L M s y := ⟨hs, hy, fun a' b' ha' hb' => by
      linarith [hmax.2.2 a' b' ha' hb', mul_nonpos_of_nonpos_of_nonneg (by linarith : α - s ≤ 0)
        hF.le, mul_nonpos_of_nonpos_of_nonneg (by linarith : β - y ≤ 0) hH.le]⟩
    obtain ⟨rfl, rfl⟩ := isMax_unique L M hmax hsy
    linarith
  · have h1 := H_anti_b M ha hb hle
    have h2 := H_mono_a M hs hy has
    linarith

theorem beta_lt {s y : ℝ} (hs : 0 < s) (hy : 0 < y) (hF : F L s y < 0) (hH : H M s y < 0) :
    β < y := by
  obtain ⟨ha, hb, hF0, hH0⟩ := (isMax_iff L M).mp hmax
  by_contra hle
  rw [not_lt] at hle
  rcases le_or_gt s α with has | has
  · have hg := ell_le_grad L M hs hy ha hb
    have hsy : IsMax L M s y := ⟨hs, hy, fun a' b' ha' hb' => by
      linarith [hmax.2.2 a' b' ha' hb', mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ α - s)
        hF.le, mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ β - y) hH.le]⟩
    obtain ⟨rfl, rfl⟩ := isMax_unique L M hmax hsy
    linarith
  · have h1 := H_anti_b M ha hy hle
    have h2 := H_mono_a M ha hy has
    linarith

/-- The rectangle certificate: positive scores at a lower-left corner and negative
scores at an upper-right corner put the maximizer strictly inside. -/
theorem mem_rect {a0 a1 b0 b1 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (ha1 : 0 < a1) (hb1 : 0 < b1)
    (hF0 : 0 < F L a0 b0) (hH0 : 0 < H M a0 b0) (hF1 : F L a1 b1 < 0) (hH1 : H M a1 b1 < 0) :
    α ∈ Ioo a0 a1 ∧ β ∈ Ioo b0 b1 :=
  ⟨⟨alpha_gt hmax ha0 hb0 hF0 hH0, alpha_lt hmax ha1 hb1 hF1 hH1⟩,
    ⟨beta_gt hmax ha0 hb0 hF0 hH0, beta_lt hmax ha1 hb1 hF1 hH1⟩⟩

end

/-! ### Existence -/

theorem continuousAt_ell {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) :
    ContinuousAt (fun p : ℝ × ℝ => ell L M p.1 p.2) p := by
  have c1 : ContinuousAt (fun q : ℝ × ℝ => log (Gamma q.1)) p :=
    (logGamma_hasDerivAt h1).continuousAt.comp continuousAt_fst
  have c2 : ContinuousAt (fun q : ℝ × ℝ => log (Gamma q.2)) p :=
    (logGamma_hasDerivAt h2).continuousAt.comp continuousAt_snd
  have c3 : ContinuousAt (fun q : ℝ × ℝ => log (Gamma (q.1 + q.2))) p :=
    ContinuousAt.comp (g := fun y => log (Gamma y)) (f := fun q : ℝ × ℝ => q.1 + q.2)
      (logGamma_hasDerivAt (add_pos h1 h2)).continuousAt (by fun_prop)
  simp only [ell, logB]
  exact (((continuousAt_fst.sub continuousAt_const).mul continuousAt_const).add
    ((continuousAt_snd.sub continuousAt_const).mul continuousAt_const)).sub ((c1.add c2).sub c3)

theorem exists_isMax_of_rect {a0 a1 b0 b1 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (ha : a0 < a1)
    (hb : b0 < b1) (hF0 : 0 < F L a0 b0) (hH0 : 0 < H M a0 b0) (hF1 : F L a1 b1 < 0)
    (hH1 : H M a1 b1 < 0) : ∃ α β, IsMax L M α β := by
  set R := Icc a0 a1 ×ˢ Icc b0 b1
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hRne : R.Nonempty := ⟨(a0, b0), ⟨le_rfl, ha.le⟩, ⟨le_rfl, hb.le⟩⟩
  have hc : ContinuousOn (fun p : ℝ × ℝ => ell L M p.1 p.2) R := fun p hp =>
    (continuousAt_ell L M (by linarith [hp.1.1] : 0 < p.1)
      (by linarith [hp.2.1] : 0 < p.2)).continuousWithinAt
  obtain ⟨⟨a, b⟩, ⟨⟨ha0', ha1'⟩, ⟨hb0', hb1'⟩⟩, hmax⟩ := hR.exists_isMaxOn hRne hc
  dsimp only at ha0' ha1' hb0' hb1'
  have hpa : 0 < a := by linarith
  have hpb : 0 < b := by linarith
  -- slices
  have dA : ∀ a', 0 < a' → HasDerivAt (fun t => ell L M t b) (F L a' b) a' := fun a' h => by
    have := hasDerivAt_line L M (a := 0) (b := b) (u := 1) (v := 0) (s := a')
      (by simpa using h) (by simpa using hpb)
    simpa using this
  have dB : ∀ b', 0 < b' → HasDerivAt (fun t => ell L M a t) (H M a b') b' := fun b' h => by
    have := hasDerivAt_line L M (a := a) (b := 0) (u := 0) (v := 1) (s := b')
      (by simpa using hpa) (by simpa using h)
    simpa using this
  have mA : ∀ t ∈ Icc a0 a1, ell L M t b ≤ ell L M a b := fun t ht =>
    isMaxOn_iff.mp hmax (t, b) (Set.mk_mem_prod ht ⟨hb0', hb1'⟩)
  have mB : ∀ t ∈ Icc b0 b1, ell L M a t ≤ ell L M a b := fun t ht =>
    isMaxOn_iff.mp hmax (a, t) (Set.mk_mem_prod ⟨ha0', ha1'⟩ ht)
  -- the maximizer is not on the left or right face
  have hFleft : a0 < a := by
    rcases ha0'.lt_or_eq with h | h
    · exact h
    · subst h
      have := deriv_nonpos_of_right (dA a0 ha0) ha fun t ht => mA t ⟨ht.1.le, ht.2.le⟩
      rcases hb0'.lt_or_eq with h' | h'
      · linarith [F_mono_b L ha0 hb0 h']
      · rw [← h'] at this; linarith
  have hFright : a < a1 := by
    rcases ha1'.lt_or_eq with h | h
    · exact h
    · subst h
      have := deriv_nonneg_of_left (dA a hpa) hFleft fun t ht => mA t ⟨ht.1.le, ht.2.le⟩
      rcases hb1'.lt_or_eq with h' | h'
      · linarith [F_mono_b L hpa hpb h']
      · rw [h'] at this; linarith
  have hHlow : b0 < b := by
    rcases hb0'.lt_or_eq with h | h
    · exact h
    · subst h
      have := deriv_nonpos_of_right (dB b0 hb0) hb fun t ht => mB t ⟨ht.1.le, ht.2.le⟩
      linarith [H_mono_a M ha0 hb0 hFleft]
  have hHhigh : b < b1 := by
    rcases hb1'.lt_or_eq with h | h
    · exact h
    · subst h
      have := deriv_nonneg_of_left (dB b hpb) hHlow fun t ht => mB t ⟨ht.1.le, ht.2.le⟩
      linarith [H_mono_a M hpa hpb hFright]
  have hF : F L a b = 0 := le_antisymm
    (deriv_nonpos_of_right (dA a hpa) hFright fun t ht => mA t ⟨by linarith [ht.1], ht.2.le⟩)
    (deriv_nonneg_of_left (dA a hpa) hFleft fun t ht => mA t ⟨ht.1.le, by linarith [ht.2]⟩)
  have hH : H M a b = 0 := le_antisymm
    (deriv_nonpos_of_right (dB b hpb) hHhigh fun t ht => mB t ⟨by linarith [ht.1], ht.2.le⟩)
    (deriv_nonneg_of_left (dB b hpb) hHlow fun t ht => mB t ⟨ht.1.le, by linarith [ht.2]⟩)
  exact ⟨a, b, (isMax_iff L M).mpr ⟨hpa, hpb, hF, hH⟩⟩

/-- Corners exist when `exp L + exp M < 1`, so a maximizer exists. -/
theorem exists_isMax (hpq : exp L + exp M < 1) : ∃ α β, IsMax L M α β := by
  have hp := exp_pos L
  have hq := exp_pos M
  have hL : L < 0 := by
    have : exp L < exp 0 := by rw [exp_zero]; linarith
    exact exp_lt_exp.mp this
  have hM : M < 0 := by
    have : exp M < exp 0 := by rw [exp_zero]; linarith
    exact exp_lt_exp.mp this
  -- lower corner `(ε, ε)`
  set K := 1 - L - M
  have hK : 1 < K := by simp only [K]; linarith
  set ε := 1 / (2 * K)
  have hε : 0 < ε := by positivity
  have hεK : 1 / ε - 1 / (ε + ε) = K := by simp only [ε]; field_simp; ring
  have hlow := psi_incr_ge hε hε
  rw [hεK] at hlow
  have hF0 : 0 < F L ε ε := by simp only [F]; linarith
  have hH0 : 0 < H M ε ε := by simp only [H]; linarith
  -- upper corner `(R u, R v)` with `u - p = v - q = w`
  set w := (1 - exp L - exp M) / 2
  have hw : 0 < w := by simp only [w]; linarith
  set u := exp L + w
  set v := exp M + w
  have huv : u + v = 1 := by simp only [u, v, w]; ring
  set R := 1 / w + 1
  have hRw : 1 < R * w := by simp only [R]; field_simp; linarith
  have hR : 0 < R := by positivity
  have hRu : 1 < R * u := by simp only [u]; nlinarith
  have hRv : 1 < R * v := by simp only [v]; nlinarith
  have hsum : R * u + R * v = R := by rw [← mul_add, huv, mul_one]
  have hF1 : F L (R * u) (R * v) < 0 := by
    have h1 := psi_le_log (by positivity : 0 < R * u + R * v)
    have h2 := log_sub_one_le_psi hRu
    have h3 : log (R * exp L) < log (R * u - 1) := by
      apply log_lt_log (by positivity); simp only [u]; nlinarith
    rw [log_mul hR.ne' (exp_pos L).ne', log_exp] at h3
    rw [hsum] at h1
    simp only [F]; rw [hsum]; linarith
  have hH1 : H M (R * u) (R * v) < 0 := by
    have h1 := psi_le_log (by positivity : 0 < R * u + R * v)
    have h2 := log_sub_one_le_psi hRv
    have h3 : log (R * exp M) < log (R * v - 1) := by
      apply log_lt_log (by positivity); simp only [v]; nlinarith
    rw [log_mul hR.ne' (exp_pos M).ne', log_exp] at h3
    rw [hsum] at h1
    simp only [H]; rw [hsum]; linarith
  have hε1 : ε < 1 := by
    simp only [ε]; rw [div_lt_one (by positivity)]; linarith
  exact exists_isMax_of_rect L M hε hε (by linarith) (by linarith) hF0 hH0 hF1 hH1

end

/-! ### Data -/

variable {n : ℕ} (x : Fin n → ℝ)

/-- Log likelihood of the Beta distribution with shapes `a`, `b`. -/
noncomputable def loglik (a b : ℝ) : ℝ :=
  ∑ i, ((a - 1) * log (x i) + (b - 1) * log (1 - x i) - logB a b)

noncomputable def meanL : ℝ := (∑ i, log (x i)) / n
noncomputable def meanM : ℝ := (∑ i, log (1 - x i)) / n

/-- `(a, b)` is a maximum likelihood estimate. -/
def IsMLE (a b : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ a' b', 0 < a' → 0 < b' → loglik x a' b' ≤ loglik x a b

variable {x}

section
variable (hn : 0 < n)
include hn

theorem loglik_eq (a b : ℝ) : loglik x a b = n * ell (meanL x) (meanM x) a b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold loglik ell meanL meanM
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, ← Finset.mul_sum, nsmul_eq_mul]
  field_simp

theorem isMLE_iff_isMax {a b : ℝ} : IsMLE x a b ↔ IsMax (meanL x) (meanM x) a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [IsMLE, IsMax, loglik_eq hn]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₄_congr fun a' b' _ _ => ?_))
  exact ⟨fun h => le_of_mul_le_mul_left h hn', fun h => mul_le_mul_of_nonneg_left h hn'.le⟩

/-- Claim M3, uniqueness part, in score form: the MLE is the positive zero of both
scores. -/
theorem isMLE_iff {a b : ℝ} :
    IsMLE x a b ↔ 0 < a ∧ 0 < b ∧ F (meanL x) a b = 0 ∧ H (meanM x) a b = 0 := by
  rw [isMLE_iff_isMax hn, isMax_iff]

theorem loglik_strictConcaveOn :
    StrictConcaveOn ℝ (Ioi 0 ×ˢ Ioi 0) (fun p : ℝ × ℝ => loglik x p.1 p.2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [loglik_eq hn]
  obtain ⟨hconv, hsc⟩ := ell_strictConcaveOn (meanL x) (meanM x)
  refine ⟨hconv, fun p hp q hq hne a b ha hb hab => ?_⟩
  have := mul_lt_mul_of_pos_left (hsc hp hq hne ha hb hab) hn'
  simp only [smul_eq_mul] at this ⊢
  nlinarith

variable (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
include hx

/-- Strict AM–GM on `x` and `1 - x`. -/
theorem expL_add_expM_lt (hnc : ∃ i j, x i ≠ x j) : exp (meanL x) + exp (meanM x) < 1 := by
  have hx0 : ∀ i, 0 < x i := fun i => (hx i).1
  have hx1 : ∀ i, 0 < 1 - x i := fun i => by linarith [(hx i).2]
  obtain ⟨i, j, hij⟩ := hnc
  have g1 := GammaModel.gap_pos hn hx0 ⟨i, j, hij⟩
  have g2 := GammaModel.gap_pos (x := fun i => 1 - x i) hn hx1 ⟨i, j, fun h => hij (by linarith)⟩
  unfold GammaModel.gap at g1 g2
  have m1 := GammaModel.mean_pos hn hx0
  have m2 := GammaModel.mean_pos (x := fun i => 1 - x i) hn hx1
  have e1 : exp (meanL x) < GammaModel.mean x := by
    rw [← exp_log m1]; exact exp_lt_exp.mpr (by unfold meanL; unfold GammaModel.meanLog at g1; linarith)
  have e2 : exp (meanM x) < GammaModel.mean (fun i => 1 - x i) := by
    rw [← exp_log m2]; exact exp_lt_exp.mpr (by unfold meanM; unfold GammaModel.meanLog at g2; linarith)
  have hsum : GammaModel.mean x + GammaModel.mean (fun i => 1 - x i) = 1 := by
    have hn'' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    unfold GammaModel.mean
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  linarith

/-- Claim M3: a nonconstant sample in `(0, 1)` has exactly one MLE. -/
theorem existsUnique_mle (hnc : ∃ i j, x i ≠ x j) : ∃! p : ℝ × ℝ, IsMLE x p.1 p.2 := by
  obtain ⟨α, β, h⟩ := exists_isMax _ _ (expL_add_expM_lt hn hx hnc)
  refine ⟨(α, β), (isMLE_iff_isMax hn).mpr h, ?_⟩
  rintro ⟨a, b⟩ hab
  obtain ⟨rfl, rfl⟩ := isMax_unique _ _ ((isMLE_iff_isMax hn).mp hab) h
  rfl

end

/-! ### The searches -/

section
variable {α β : ℝ} (hn : 0 < n) (hmle : IsMLE x α β)
include hn hmle

/-- Claim M4: the rectangle certificate. -/
theorem mle_mem_rect {a0 a1 b0 b1 : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (ha1 : 0 < a1)
    (hb1 : 0 < b1) (hF0 : 0 < F (meanL x) a0 b0) (hH0 : 0 < H (meanM x) a0 b0)
    (hF1 : F (meanL x) a1 b1 < 0) (hH1 : H (meanM x) a1 b1 < 0) :
    α ∈ Ioo a0 a1 ∧ β ∈ Ioo b0 b1 :=
  mem_rect ((isMLE_iff_isMax hn).mp hmle) ha0 hb0 ha1 hb1 hF0 hH0 hF1 hH1

/-- The rectangle route's conclusion: if the certified box lies inside the rounding cell
of word `k` for `α` and of word `j` for `β`, those are the nearest-even words. -/
theorem rne_of_rect (f : Format) {a0 a1 b0 b1 : ℝ} {k j : ℕ} (ha0 : 0 < a0) (hb0 : 0 < b0)
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hF0 : 0 < F (meanL x) a0 b0) (hH0 : 0 < H (meanM x) a0 b0)
    (hF1 : F (meanL x) a1 b1 < 0) (hH1 : H (meanM x) a1 b1 < 0)
    (hk : k ≤ f.inf) (klo : k = 0 ∨ f.mid (k - 1) ≤ a0) (khi : k = f.inf ∨ a1 ≤ f.mid k)
    (hj : j ≤ f.inf) (jlo : j = 0 ∨ f.mid (j - 1) ≤ b0) (jhi : j = f.inf ∨ b1 ≤ f.mid j) :
    f.IsRNE α k ∧ f.IsRNE β j := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := mle_mem_rect hn hmle ha0 hb0 ha1 hb1 hF0 hH0 hF1 hH1
  refine ⟨⟨hk, ?_, ?_⟩, ⟨hj, ?_, ?_⟩⟩
  · rcases klo with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
  · rcases khi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
  · rcases jlo with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))
  · rcases jhi with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by linarith))

variable (f : Format) {last : Bool} {sign : ℕ → Bool → ℤ} {k : ℕ} {bit : Bool}

/-- Claim M5 for the first shape: an oracle that answers `+` at a boundary `s` only
after finding a trial `y > 0` with both scores positive at `(s, y)`, and `-` only after
finding one with both negative, drives `locate` to the nearest-even word of `α`, or
on the last pass to a faithful word. -/
theorem locate_alpha
    (hpos : ∀ k m', 0 < sign k m' → 0 < f.point k m' →
      ∃ y, 0 < y ∧ 0 < F (meanL x) (f.point k m') y ∧ 0 < H (meanM x) (f.point k m') y)
    (hneg : ∀ k m', sign k m' < 0 → 0 < f.point k m' ∧
      ∃ y, 0 < y ∧ F (meanL x) (f.point k m') y < 0 ∧ H (meanM x) (f.point k m') y < 0)
    (hres : f.locate last sign 0 f.inf = some (k, bit)) :
    (bit = true → f.IsRNE α k) ∧ (bit = false → f.Faithful α k) := by
  have hmax := (isMLE_iff_isMax hn).mp hmle
  refine f.locate_sound hmax.1 (fun k m' => ⟨fun hs => ?_, fun hs => ?_⟩) hres
  · rcases le_or_gt (f.point k m') 0 with hp | hp
    · linarith [hmax.1]
    · obtain ⟨y, hy, hF, hH⟩ := hpos k m' hs hp
      exact alpha_gt hmax hp hy hF hH
  · obtain ⟨hp, y, hy, hF, hH⟩ := hneg k m' hs
    exact alpha_lt hmax hp hy hF hH

/-- Claim M5 for the second shape: the C code swaps the roles of `x` and `1 - x`, so
the boundary is the second argument and the trial point the first. -/
theorem locate_beta
    (hpos : ∀ k m', 0 < sign k m' → 0 < f.point k m' →
      ∃ y, 0 < y ∧ 0 < F (meanL x) y (f.point k m') ∧ 0 < H (meanM x) y (f.point k m'))
    (hneg : ∀ k m', sign k m' < 0 → 0 < f.point k m' ∧
      ∃ y, 0 < y ∧ F (meanL x) y (f.point k m') < 0 ∧ H (meanM x) y (f.point k m') < 0)
    (hres : f.locate last sign 0 f.inf = some (k, bit)) :
    (bit = true → f.IsRNE β k) ∧ (bit = false → f.Faithful β k) := by
  have hmax := (isMLE_iff_isMax hn).mp hmle
  refine f.locate_sound hmax.2.1 (fun k m' => ⟨fun hs => ?_, fun hs => ?_⟩) hres
  · rcases le_or_gt (f.point k m') 0 with hp | hp
    · linarith [hmax.2.1]
    · obtain ⟨y, hy, hF, hH⟩ := hpos k m' hs hp
      exact beta_gt hmax hy hp hF hH
  · obtain ⟨hp, y, hy, hF, hH⟩ := hneg k m' hs
    exact beta_lt hmax hy hp hF hH

end

end CrMle.BetaModel
