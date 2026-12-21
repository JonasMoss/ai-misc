import CrMle.Format

/-!
# The rounding-cell search

`locate` in `src/common/search.h`, transcribed: a binary search over the
words `0 .. inf`, driven by a sign oracle that compares the exact estimate
with a word or with the midpoint above it. `locate_sound` proves that a
nearest answer is the round-to-nearest-even word and a faithful answer is
faithful, for every oracle whose nonzero answers are correct; the oracle may
answer zero (undecided) anywhere. `locate_decisive` proves that strict
signs at every tested midpoint always give a nearest answer.

What remains outside Lean is that the C oracles (`gamma_bound`,
`beta_side_at`, the binary64 filters) are correct when they answer nonzero:
directed MPFR rounding and the hand error budgets.
-/

namespace CrMle.Format

variable (f : Format)

/-- The point that `sign k mid` compares with: the midpoint above word `k`
when `mid`, else the value of word `k`. -/
noncomputable def point (k : ℕ) (mid : Bool) : ℝ := if mid then f.mid k else f.val k

/-- A sign oracle for the exact estimate `x`: a positive answer means `x`
lies above the point, a negative one below it. Zero carries no information. -/
def SignSound (x : ℝ) (sign : ℕ → Bool → ℤ) : Prop :=
  ∀ k m, (0 < sign k m → f.point k m < x) ∧ (sign k m < 0 → x < f.point k m)

/-- The search on words `l .. h`. `some (k, true)`: nearest; `some (k, false)`:
faithful, only on the last pass; `none`: retry at higher precision. -/
def locate (last : Bool) (sign : ℕ → Bool → ℤ) (l h : ℕ) : Option (ℕ × Bool) :=
  if l < h then
    if 0 < sign (l + (h - l) / 2) true then locate last sign (l + (h - l) / 2 + 1) h
    else if sign (l + (h - l) / 2) true < 0 then locate last sign l (l + (h - l) / 2)
    else if last ∧ (l + (h - l) / 2 = 0 ∨ sign (l + (h - l) / 2) false = 1) ∧
        (f.inf ≤ l + (h - l) / 2 + 1 ∨ sign (l + (h - l) / 2 + 1) false = -1) then
      some (l + (h - l) / 2 + (l + (h - l) / 2) % 2, false)
    else none
  else some (l, true)
termination_by h - l
decreasing_by all_goals omega

/-- Strictly between two adjacent words, both are faithful. -/
theorem faithful_between {x : ℝ} {j : ℕ} (hx : 0 < x) (hj : j < f.inf)
    (hlo : j = 0 ∨ f.val j < x) (hhi : f.inf ≤ j + 1 ∨ x < f.val (j + 1)) :
    f.Faithful x j ∧ f.Faithful x (j + 1) := by
  have hvx : j = 0 ∨ f.val (j - 1) < x := by
    rcases hlo with h | h
    · exact Or.inl h
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact Or.inl h0
      · exact Or.inr ((f.val_strictMono (show j - 1 < j by omega)).trans h)
  refine ⟨⟨hj.le, hvx, hhi⟩, ⟨hj, ?_, ?_⟩⟩
  · rcases hlo with h | h
    · subst h; exact Or.inr (by rw [Nat.add_sub_cancel, f.val_zero]; exact hx)
    · exact Or.inr (by simpa using h)
  · rcases hhi with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (h.trans (f.val_strictMono (Nat.lt_succ_self _)))

theorem locate_sound_aux {x : ℝ} {sign : ℕ → Bool → ℤ} {last : Bool} (hx : 0 < x)
    (hs : f.SignSound x sign) (d : ℕ) :
    ∀ l h, h - l = d → h ≤ f.inf → l ≤ h →
      (l = 0 ∨ f.mid (l - 1) < x) → (h = f.inf ∨ x < f.mid h) →
      ∀ k b, f.locate last sign l h = some (k, b) →
        (b = true → f.IsRNE x k) ∧ (b = false → f.Faithful x k) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro l h hd hh hlh lo hi k b hres
  rw [locate] at hres
  set j := l + (h - l) / 2 with hjdef
  split_ifs at hres with hlt h1 h2 h3
  · -- the estimate is above mid j
    have hj : f.mid j < x := by simpa [point] using (hs j true).1 h1
    refine ih (h - (j + 1)) (by omega) (j + 1) h rfl hh (by omega) ?_ hi k b hres
    exact Or.inr (by simpa using hj)
  · -- the estimate is below mid j
    have hj : x < f.mid j := by simpa [point] using (hs j true).2 h2
    exact ih (j - l) (by omega) l j rfl (by omega) (by omega) lo (Or.inr hj) k b hres
  · -- undecided on the last pass: both neighbours are strictly enclosing
    obtain ⟨-, hlo, hhi⟩ := h3
    have hlo' : j = 0 ∨ f.val j < x := by
      rcases hlo with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by simpa [point] using (hs j false).1 (by rw [h0]; norm_num))
    have hhi' : f.inf ≤ j + 1 ∨ x < f.val (j + 1) := by
      rcases hhi with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (by simpa [point] using (hs (j + 1) false).2 (by rw [h0]; norm_num))
    have hpair := f.faithful_between hx (by omega) hlo' hhi'
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    refine ⟨by simp, fun _ => ?_⟩
    rcases Nat.mod_two_eq_zero_or_one j with hm | hm <;> rw [hm]
    · exact hpair.1
    · exact hpair.2
  · -- the cell is empty: l = h, strictly between its two midpoints
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hlh' : l = h := by omega
    subst hlh'
    refine ⟨fun _ => ⟨hh, ?_, ?_⟩, by simp⟩
    · rcases lo with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
    · rcases hi with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)

/-- The search over all words, as the C calls it. A nearest answer is the
round-to-nearest-even word of the exact estimate, and a faithful answer is
faithful. -/
theorem locate_sound {x : ℝ} {sign : ℕ → Bool → ℤ} {last : Bool} {k : ℕ} {b : Bool}
    (hx : 0 < x) (hs : f.SignSound x sign) (hres : f.locate last sign 0 f.inf = some (k, b)) :
    (b = true → f.IsRNE x k) ∧ (b = false → f.Faithful x k) :=
  f.locate_sound_aux hx hs _ 0 f.inf rfl le_rfl (Nat.zero_le _) (Or.inl rfl) (Or.inl rfl) k b hres

/-- Strict signs at every tested midpoint always give a nearest answer. -/
theorem locate_decisive {sign : ℕ → Bool → ℤ} {last : Bool}
    (hdec : ∀ j, sign j true ≠ 0) (l h : ℕ) :
    ∃ k, f.locate last sign l h = some (k, true) := by
  induction hd : h - l using Nat.strong_induction_on generalizing l h with
  | _ d ih =>
  rw [locate]
  split_ifs with hlt h1 h2
  · exact ih (h - (l + (h - l) / 2 + 1)) (by omega) _ h rfl
  · exact ih (l + (h - l) / 2 - l) (by omega) l _ rfl
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) (hdec _)
  · exact absurd (le_antisymm (not_lt.mp h1) (not_lt.mp h2)) (hdec _)
  · exact ⟨l, rfl⟩

/-- An oracle that reports the sign of a strictly decreasing residual with
root `x` is sound: a positive residual at a point means the point is below
`x`, a negative one that it is above. Points at or below zero (word 0) need
no residual, since `x > 0`; a negative answer there is excluded. -/
theorem signSound_of_residual {r : ℝ → ℝ} {x : ℝ} {sign : ℕ → Bool → ℤ}
    (hr : StrictAntiOn r (Set.Ioi 0)) (hx : 0 < x) (hroot : r x = 0)
    (hpos : ∀ k m, 0 < sign k m → 0 < f.point k m → 0 < r (f.point k m))
    (hneg : ∀ k m, sign k m < 0 → 0 < f.point k m ∧ r (f.point k m) < 0) :
    f.SignSound x sign := by
  intro k m
  constructor
  · intro hs
    by_cases hp : 0 < f.point k m
    · have h := hpos k m hs hp
      by_contra hle; rw [not_lt] at hle
      have : r (f.point k m) ≤ r x :=
        hr.antitoneOn (show x ∈ Set.Ioi 0 from hx) (show f.point k m ∈ Set.Ioi 0 from hp) hle
      linarith
    · linarith [not_lt.mp hp]
  · intro hs
    obtain ⟨hp, h⟩ := hneg k m hs
    by_contra hle; rw [not_lt] at hle
    have : r x ≤ r (f.point k m) :=
      hr.antitoneOn (show f.point k m ∈ Set.Ioi 0 from hp) (show x ∈ Set.Ioi 0 from hx) hle
    linarith

end CrMle.Format
