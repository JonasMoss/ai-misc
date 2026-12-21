import CrMle.GammaCheck

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem sample_check :
  GammaMLE.check ([(1 / 1 : Rat), (2 / 1 : Rat), (3 / 1 : Rat), (4 / 1 : Rat), (5 / 1 : Rat)] : List Rat) (370164381000833 / 100000000000000 : Rat) (370164381000931 / 100000000000000 : Rat) (370164381000833 / 300000000000000 : Rat) (370164381000931 / 300000000000000 : Rat) (1 / 1000000000000 : Rat) = true := by decide +kernel

theorem sample_mle :
  (∃ a b, CrMle.GammaModel.IsMLE (GammaMLE.data ([(1 / 1 : Rat), (2 / 1 : Rat), (3 / 1 : Rat), (4 / 1 : Rat), (5 / 1 : Rat)] : List Rat)) a b) ∧
    ∀ a b, CrMle.GammaModel.IsMLE (GammaMLE.data ([(1 / 1 : Rat), (2 / 1 : Rat), (3 / 1 : Rat), (4 / 1 : Rat), (5 / 1 : Rat)] : List Rat)) a b →
      ((370164381000833 / 100000000000000 : Rat) : ℝ) < a ∧ a < ((370164381000931 / 100000000000000 : Rat) : ℝ) ∧ ((370164381000833 / 300000000000000 : Rat) : ℝ) < b ∧ b < ((370164381000931 / 300000000000000 : Rat) : ℝ) :=
  GammaMLE.check_sound sample_check
