# Gamma MLE with a Lean certificate

Use Python 3.13 and elan with the toolchain of [verify/lean](../README.md); run `lake build` there once.

    python gamma_mle.py 1 2 3 4 5 --digits 12 --out Run1.lean
    lake env lean Run1.lean
    python test_gamma.py

Run `lake env lean` from verify/lean. Choose a fresh filename on each run. Inputs are exact positive decimal numbers or fractions. The model is an unshifted Gamma distribution with shape a and rate b. The terminal prints rounded midpoints and exact rational endpoints. This is numerical uncertainty only: the intervals have width at most 10^(-digits).

Python proposes a bracket by decimal bisection. The generated file, like [Example.lean](Example.lean), has two theorems:
- `sample_check` evaluates the rational check `GammaMLE.check` by kernel reduction (`decide +kernel`).
- `sample_mle` states the conclusion about the statistical model itself: the sample has a Gamma MLE, and every MLE has shape in (lo, hi) and rate in (rateLo, rateHi). Here `IsMLE` is the likelihood maximization of [GammaModel.lean](../CrMle/GammaModel.lean), and the proof is `GammaMLE.check_sound sample_check`.

For a constant sample, `sample_check` checks that the list is a positive constant, and `sample_mle` states that no MLE exists (`GammaMLE.const_sound`). Read the generated theorem to check its inputs. Both theorems depend only on the standard axioms propext, Classical.choice and Quot.sound.

## What the check computes

The check and its soundness proof are in [GammaCheck.lean](../CrMle/GammaCheck.lean). Reduce a positive log argument to [1,2] by inversion and powers of two, with the exponent from binary lengths. With z=(x-1)/(x+1), use the first 21 terms of 2 atanh z. Since 0≤z≤1/3, the omitted tail is below 2 (1/3)^43 / (43 (8/9)) < 10^-20. The radius budgets this error for the reduced argument and every copy of log 2.

Set y=a+20. The digamma recurrence gives
G(a)=log(a/y)+sum_{j=0}^{19} 1/(a+j)+G(y),
and with t=1/y²

    H = 1/(2y)+t/12-t²/120+t³/252-t⁴/240+t⁵/132-691t⁶/32760
    H < G(y) < H+t⁷/12.

The check compares the lower bound at the left shape endpoint with the upper bound on the log gap d of the data, and conversely at the right endpoint, and multiplies by the mean m for the rate bounds.

## Why the check works

The Lean proof `check_sound` follows these steps:
- **The log series:** the series and the exponent reduction err by at most the radius. This uses `log_atanh` and Nat.log2 bounds.
- **The G enclosure:** `gap` encloses G = log - ψ. This uses `G_shift` and `G_bernoulli` from [Enclosures.lean](../CrMle/Enclosures.lean), the latter proved without Binet's formula.
- **The data gap:** the rational d ± e encloses log(mean) - mean(log).
- **The MLE:** strict opposite signs of G - d at the two shape endpoints bracket the unique MLE shape, by M1 and M2 of [GammaModel.lean](../CrMle/GammaModel.lean). A constant sample cannot pass the check, because G is positive.

## Limits

Small-sample prototype. Fixed series lengths and precision may fail for nearly constant data, extreme scales or tight tolerances. A failed check means no certificate was produced. Try fewer digits. The generator's parsing of decimal input into the rationals of the theorem, the terminal output and termination of the Python search are not proved; the theorem's statement shows the rationals it is about.
