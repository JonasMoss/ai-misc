# Lean

A Lake project on Lean 4.37.1 and Mathlib v4.37.1. Install [elan](https://github.com/leanprover/elan), then from this folder:

    lake exe cache get
    lake build

The first command downloads Mathlib's prebuilt files (about 7 GB under .lake). The build checks every proof; a successful build with no `sorry` warning is the claim.

| File | Contents | Claims |
| --- | --- | --- |
| [CrMle/Format.lean](CrMle/Format.lean) | Binary formats from their fields, word values, midpoints, round to nearest even and faithful rounding of reals, and the sign certificates | [M6](../../CLAIMS.md#mathematics), the `decode` formulas of M13 |
| [CrMle/Locate.lean](CrMle/Locate.lean) | The rounding-cell search of `src/common/search.h`, transcribed, and its soundness for any correct sign oracle | [M13](../../CLAIMS.md#mathematics) |
| [CrMle/Digamma.lean](CrMle/Digamma.lean) | ψ as the derivative of log Γ, its recurrence and secant bounds, and G = log - ψ: strictly decreasing, positive, tending to 0, onto (0, ∞) | Part of M1 |
| [CrMle/GammaModel.lean](CrMle/GammaModel.lean) | Gamma likelihood, profile, MLE existence and uniqueness, no MLE for constant samples, the shape, rate and scale sign tests and their searches | [M1, M2](../../CLAIMS.md#mathematics) |
| [CrMle/BetaInt.lean](CrMle/BetaInt.lean) | The Beta integral, Γ(a) Γ(b) = Γ(a+b) B(a, b), and strict midpoint log-convexity of B by Cauchy–Schwarz | Part of M3 |
| [CrMle/BetaModel.lean](CrMle/BetaModel.lean) | Beta likelihood: strict concavity, existence and uniqueness of the MLE, the rectangle certificate, the coordinate sign tests and their searches | [M3, M4, M5](../../CLAIMS.md#mathematics) |
| [CrMle/Enclosures.lean](CrMle/Enclosures.lean) | Truncation bounds of the binary64 filters: the atanh log tail, the shift identity for G and ψ, the Bernoulli bound hB(1/y) < G(y) < hB(1/y) + y^-14/12 for y ≥ 16, and 0 ≤ G(x)-G(y) ≤ 1/x-1/y | The truncation parts of the [filter budget](../../SHAPE.md#error-budget-of-the-filter) |
| [CrMle/Fallback.lean](CrMle/Fallback.lean) | Gamma fallback separation: (1/x-1/y)/2 ≤ G(x)-G(y), format spacing 2^-(p+1), residual gaps at a midpoint and its neighbours, 2^-2155 for binary64, and decisive neighbour tests | Separation half of N1's faithful claim |
| [CrMle/Gauss.lean](CrMle/Gauss.lean) | Gauss's digamma theorem at rationals: ψ(p/q) = -γ - log q - (π/2) cot(πp/q) + Σ cos(2πkp/q) log(2 sin(πk/q)), and its complex form, via Σ z^m/m = -log(1-z) on the unit circle (Dirichlet and Abel) and a root-of-unity filter | The Gauss input of M7 and M9 |
| [CrMle/Baker.lean](CrMle/Baker.lean) | The arithmetic lemma from Baker's theorem as the premise `BakerTheorem`: algebraic combinations of real logarithms and πi, algebraic trigonometric values at rational multiples of π, ψ(t) = -γ + (log form) - cot(πt)π/2 for rational t, and the case analysis | [M7](../../CLAIMS.md#mathematics) |
| [CrMle/GammaTie.lean](CrMle/GammaTie.lean) | Hypothesis G as the premise `HypG`; under G no shape, rate or scale of a rational sample is rational; from Baker alone a rational shape would make γ transcendental; the Gamma strict searches terminate under G | [M9](../../CLAIMS.md#mathematics), Gamma part of M12 |
| [CrMle/BetaSym.lean](CrMle/BetaSym.lean) | Reflection-symmetric samples: equal shapes, neither rational, and termination of the Beta strict searches, from Baker without hypothesis B | Symmetric cases of M10 and M12 |
| [CrMle/Ties.lean](CrMle/Ties.lean) | Tie results from the arithmetic lemma as the premise `DigammaLemma`: M8 for rational samples, M10 for dyadic samples, M11 under hypothesis B; ψ(1)-ψ(1/2) = 2 log 2 and the harmonic-number step of the lemma | M8, M10, M11; the converse of M7 |
| [CrMle/BetaSep.lean](CrMle/BetaSep.lean) | Beta fallback separation: gradient inequality, the Cauchy–Schwarz defect as an integral of a square, a Stein test function with quadratic Beta moments, (S-S')σ ≥ 2 log(1+K), the y bracket [2^-1077, 2^2101] from the mean-log range, and 2^-22300 for binary64 samples | Separation half of N2's faithful claim |
| [CrMle/Strict.lean](CrMle/Strict.lean) | Termination of the strict search with the nearest word, for oracles that become decisive as precision grows: Gamma searches given no tie, Beta searches by strict score witnesses near each equalizer, finite dyadic trial grids, and the Beta no-tie premise from hypothesis B | [M12](../../CLAIMS.md#mathematics) |
| [CrMle/Tails.lean](CrMle/Tails.lean) | The binary32 shape function on its tails: for d ≤ 2^-51 the root rounds like 1/(2d), for d ≥ 2^58 like 1/d, 1,224,736,768 inputs | Part of [S1](../../CLAIMS.md#gamma-shape-function-supplied-statistic) |
| [CrMle/GammaCheck.lean](CrMle/GammaCheck.lean) | The rational check of the R4 prototype and its soundness: series, exponent reduction and G enclosures, and a passing check proves that the MLE exists and lies in the intervals | R4 |
| [gamma](gamma/README.md) | Gamma MLE prototype whose generated certificates use GammaCheck.lean | R4 |

Read the definitions in Format.lean before the theorems: `val`, `mid`, `IsRNE` and `Faithful` are what the theorems are about. `binary16`, `binary32` and `binary64` are checked against the +∞ encodings in `src/common/ieee.h`.

Lean covers mathematics, not the binaries. The sign oracles of the C code (directed MPFR enclosures and the binary64 filters) are assumed correct when they answer nonzero; that is the hand error budget in [FORMATS](../../FORMATS.md). Not covered: the floating-point rounding counts of the filters (their truncation bounds are in Enclosures.lean), MPFR itself, the MPFR error budgets, Baker's theorem (the premise of M7) and hypotheses G and B, which are premises. M12 is proved in an idealized model of converging enclosures; for Gamma it takes M9 as a premise.
