# Precision roadmap

## Priority 1: cleanup

Finish this section before new features, optimizations or inference work.

### Scope

- [x] The model set is Gamma and Beta. The Cauchy prototype was removed: it is a location-scale model, not an exponential family, has no fixed-size sufficient statistic and no unique MLE when half or more of the observations coincide, so it would need its own contracts and tie analysis.

### Claims

- [x] Keep one claims register: [CLAIMS.md](CLAIMS.md). For each claim give the exact scope (model, input and output formats, entry point, build) and its status: Lean theorem, hand proof, conditional on a named hypothesis, exhaustive computation trusting a named library, differential test, or measurement. Link to the evidence. Other documents link to the register instead of restating claims.
- [x] Use the same contract names everywhere: supplied statistic versus raw data, nearest versus faithful, and the rounded interface of the native fits (the strict interface now survives only in the references). Defined in the [vocabulary](CLAIMS.md#vocabulary).
- [x] State hypotheses G and B once. Name the results that use them, which today is only termination of the strict search. Name the results that do not: every nearest certificate and the faithful fallback.
- [x] Fix known errata. In the tail argument (then in reference/README.md, now in [SHAPE.md](SHAPE.md#reciprocal-tails)) the bound |B-r|/r ≥ B/(Nr) is false, for example M=3, r=1/3, B=3/8. The valid bound is |B-r|/r ≥ 2^(j-k) = B/(NMr) ≥ 1/(2MN) > 2^-50 whenever B ≥ r/2, so the conclusion stands.
- [x] Merge overlapping material. FIT went into GAMMA, MIXED_BENCH into MIXED and BENCH, and README became a map with one build and test section. Each argument appears once.
- [x] Separate the product from its verification. Three libraries, cr_shape, cr_gamma and cr_beta, with one entry point per fit for all nine format pairs, built by one script; references, tests, benchmarks, results and Lean under verify/. The binary32-only fits, the strict Beta interface and the 2.1 MB binary16 log table were dropped; MIXED became [FORMATS](FORMATS.md).
- [x] Add an independent differential test that shares no code with MPFR or Arb. A pure Python Decimal reference with its own digamma, trigamma and binary search found no mismatch over about 133,000 rounded outputs before the split, including near-ties within 5e-8 ulp of a midpoint, and none over the recorded seeds after it ([D2](CLAIMS.md#differential-tests)). Checked in as [test_independent.py](verify/tests/test_independent.py).

### Lean

[verify/lean](verify/lean/README.md) is a Lake project on Mathlib v4.37.1. The rounding layer, the search, both models with their sign tests, the tail inputs of the binary32 shape function, the truncation bounds of the binary64 filters, both fallback separations and every tie result are proved (M1 to M13, part of S1, and the separation halves of N1 and N2), with Baker's theorem and hypotheses G and B as premises. The R4 prototype evaluates a rational check by kernel reduction, and [GammaCheck.lean](verify/lean/CrMle/GammaCheck.lean) proves that a passing check encloses the MLE.

- [x] Move to Mathlib. Hypotheses, including Baker's theorems where used, enter as explicit premises of theorems, never as axiom declarations.
- [x] Formalize in this order, each step usable on its own:
  1. [x] Rounding layer for IEEE binary formats with ties to even. Strict signs of a strictly monotone residual at both midpoints of a cell imply nearest rounding. Strict signs at the two cell endpoints imply faithful rounding. Include zero, subnormals and the overflow threshold. Done, with the C search transcribed and proved sound against any correct sign oracle.
  2. [x] The reciprocal tail argument for the binary32 shape function. It is self-contained and covers 1,224,736,768 inputs. Done, without Binet's bounds.
  3. [x] Gamma model: profile reduction, strict decrease of log - digamma, the shape, rate and scale sign tests, existence, uniqueness and no MLE for constant samples. Done, connected to the search for every binary format.
  4. [x] Beta model: strict concavity, existence, the inward-score rectangle certificate and the coordinate sign tests. Done, connected to the search for every binary format. The identity S'(x) = -det(I)/B is needed only by the hand fallback budget; the Lean separation of step 6 avoids it.
  5. [x] Enclosure lemmas used by the checks: Binet bounds, logarithm series tails and digamma error bounds. Mathlib may lack parts of digamma theory. Done without Binet's integral: the Bernoulli remainder telescopes to two polynomial inequalities on (0, 1/16]. The floating-point rounding counts stay hand arguments.
  6. [x] Faithful fallback separation bounds for Gamma and Beta. Done: Gamma in [Fallback.lean](verify/lean/CrMle/Fallback.lean), Beta in [BetaSep.lean](verify/lean/CrMle/BetaSep.lean) (2^-22300, with the y bracket). The MPFR error accumulation stays a hand argument.
  7. [x] Tie results: the digamma lemma, the Gamma restriction and the Beta theorem, with Baker's results as premises, and termination of the strict search under G or B as premises. Done ([Gauss.lean](verify/lean/CrMle/Gauss.lean), [Baker.lean](verify/lean/CrMle/Baker.lean), [Ties.lean](verify/lean/CrMle/Ties.lean), [Strict.lean](verify/lean/CrMle/Strict.lean)): Gauss's digamma theorem at rationals, M7 from Baker's theorem as a premise, M8, M10 and M11 from M7, and M9 from G ([GammaTie.lean](verify/lean/CrMle/GammaTie.lean)), and M12 in an idealized model (Gamma from G, Beta from B and Baker). The symmetric Beta case is done too ([BetaSym.lean](verify/lean/CrMle/BetaSym.lean)), so every tie result is in Lean modulo Baker, G and B.
- [x] State plainly that Lean covers mathematics, not the C binaries. Done in [verify/lean](verify/lean/README.md) and under [Not claimed](CLAIMS.md#not-claimed). Connecting the two by refinement proofs or verified extraction is a later decision. Until then differential tests link them.

## Precision stages

Work from the smallest finite domain to the widest data and hardest rounding cells. Every row concerns both Gamma and Beta raw fits unless marked shape only. Statistics refer to the exact supplied values, not the original decimal measurements.

1. **binary16 to binary16**. Exhaust the Gamma shape function on positive finite gaps. Test subnormal, normal and overflow boundaries. Use the same rounding machinery for raw samples.
2. **binary16 to binary32 and binary32 to binary16**. Verify direct rounding in both directions. Keep the existing binary32 to binary32 path as a regression control.
3. **binary16 and binary32 to binary64**. Construct 54-bit midpoints exactly and avoid rounding the sufficient statistics first.
4. **binary64 to binary16 and binary32**. Widen the exact positive sum, enclose tiny complements and test extreme ranges.
5. **binary64 to binary64**. Combine the widest input and output. Check neighboring doubles and precision escalation.

For each stage separate the strict reference, native implementation, fallback guarantees, and optimized paths. No single-argument sweep covers all raw arrays.

## Progress

All nine pairs above have a direct-rounding Arb reference and one native implementation per model for raw observations. See [FORMATS](FORMATS.md#validation) for the test scope. The binary16 shape function is exhaustively checked in C and in the table. The binary64 filter serves binary16 and binary32 data with 16- and 32-bit outputs; binary64 data always take MPFR.

## Optimization work, easiest first

See [measurements](BENCH.md#formats).

- [x] Benchmark every input and output width. Include rare precision escalation and memory use.
- [x] Reuse the binary32 filters for binary16 data and direct binary16 output. Never narrow a rounded binary32 estimate as a shortcut.
- [x] Add double-double estimates and directed MPFR checks for Gamma binary64 output from binary16 and binary32 observations.
- [x] Run the Beta rectangle certificate on a curvature-scaled box in every MPFR pass, for every format pair, before the coordinate search. Directed corner checks only.
- [x] Group equal observations in the MPFR passes; count large binary16 samples exactly.
- [ ] Accelerate log accumulation for binary64 output from large binary32 (and binary16) samples, which costs one 160-bit MPFR log per distinct value. Benchmark the reduction separately from the solver.
  - [ ] Prototype a scalar range-reduced log with bounded approximation and summation error, or a double-double log with a proved bound. Include Beta's log1p(-x) near both endpoints and Gamma's nearly constant samples.
  - [ ] Feed outward bounds into the existing checks. Recompute from the original observations with MPFR if the bounds are too wide. Compare output words, certification masks, fallback rates and time against the reference build.
- [ ] Optimize binary64 input accumulation with exact sums and bounded logarithms, including nearly constant and extreme data.
- [ ] Extend SIMD only after differential tests and a review of the new error budgets.
- [ ] Consider bfloat16 separately after the IEEE paths are stable.

## Exploratory research questions

These are possibilities to investigate. No implementation, delivery order or rounding guarantee is assumed. For each idea, distinguish the statistical target and its coverage from numerical error in evaluating it. A correctly rounded approximation can still have poor small-sample coverage.

### How much of a Schweder-Hjort confidence curve could we certify?

Gamma shape looks like a useful first experiment. With d = log(mean(x)) - mean(log(x)), define h(a) = a log(a) - log Gamma(a) - a(1+d). The profile deviance is D(a) = 2n [h(shape_mle) - h(a)]. The Wilks curve cc(a) = erf(sqrt(D(a)/2)) has its minimum at the MLE. Its 0.95 sublevel set gives the approximate 95% confidence set. Profiling out the rate requires no iterative solve per query.

| Scope | Question to investigate |
|---|---|
| One evaluation | Can we bound cancellation near the minimum and compute tiny tail probabilities directly even when cc rounds to one? |
| Any finite grid | Can one fit serve a different number of queries on each call, with independent rounding status per point? Measure shared setup, per-point cost and the cost of revisiting raw data for tighter bounds. |
| Between grid points | Can we enclose the minimum and bound every value between adjacent queries? Can adaptive subdivision guarantee a plotting tolerance over a specified domain? Branch monotonicity is settled: h''(a) = 1/a - trigamma(a) < 0, so D is strictly convex and every sublevel set is an interval. |
| Inversion | Can we certify both endpoints at arbitrary confidence levels directly from the curve, including levels near zero and one? |
| Related outputs | When does a signed root give a valid confidence distribution? Explore quantiles, densities, p-values and orientation under decreasing transformations. |

Near the minimum, avoid subtracting h values. For any base point c > 0, h(c) - h(a) = B_lgamma(a, c) - B_xlogx(a, c) + (a - c) r(c), where r(c) = d - log(c) + digamma(c), B_f(a, c) = f(a) - f(c) - f'(c)(a - c) is a Bregman divergence and xlogx is x log x. At the exact MLE r vanishes, so D(a)/(2n) = B_lgamma(a, â) - B_xlogx(a, â) without cancellation. Basing D at a rounded MLE gives a value that is too small and can be negative near â. Use an enclosure of the exact MLE instead.

A finite grid alone says nothing about interpolation error. An enclosure over a continuum and a proof of correct rounding for every representable query are different goals. Investigate exact zeros, midpoint ties, termination and faithful fallback separately for each output.

For Gamma mean mu, try reusing the inverse shape equation with gap d + r - 1 - log(r), where r = mean(x)/mu. With mu fixed and the rate set to a/mu, the shape score is zero exactly when log(a) - digamma(a) equals this gap. Since r - 1 - log(r) ≥ 0, the modified gap is at least d and stays in the solver's domain. Evaluate r - 1 - log(r) without cancellation near r = 1. Carry an enclosure of the modified gap into the solve. Compare this with constrained fits for Beta mean and precision.

### Exact intervals for the Gamma shape

The Wilks set is approximate. In simulations with 4,000 samples per setting at shapes 0.5 and 2, its nominal 95% set covered the true shape about 90% of the time at n = 5, 93% at n = 10 and 94% at n = 20. An exact alternative exists.

The gap d is scale invariant, so its law depends only on the shape a and n. Writing W = x/sum(x), W ~ Dirichlet(a, ..., a) and d = -log(n) - mean(log W). This Dirichlet family is a one-parameter exponential family in sum(log W), so it has monotone likelihood ratio, and d is stochastically decreasing in a. Hence C(a) = P_a(d ≤ d_obs) increases from 0 to 1 and is a confidence distribution. Because d is continuous, C(a_true) is exactly uniform. The equal-tailed set {α/2 ≤ C(a) ≤ 1 - α/2} has coverage exactly 1 - α for every n ≥ 2 and every rate. By Basu's theorem d is independent of the sample mean, which is complete sufficient for the rate at fixed shape. Conditioning on the nuisance statistic therefore changes nothing.

The endpoints solve C(a) = α/2 and C(a) = 1 - α/2. Each is a monotone sign test at rounding boundaries, so the existing nearest and faithful machinery applies once C has certified enclosures.

| Case | Evaluating C |
|---|---|
| n = 2 | With W ~ Beta(a, a), d = -log(4W(1-W))/2. Thus C(a) = 1 - 2 I_w(a, a), where w = (1 - sqrt(1 - exp(-2 d_obs)))/2 and I is the regularized incomplete beta function, which Arb can enclose. |
| General n | No closed-form distribution function. The moment generating function is E exp(t d) = n^(-t) Gamma(na) Gamma(a - t/n)^n / (Gamma(na - t) Gamma(a)^n) for t < na. This needs certified inversion or integration. |
| Fixed level, binary16 output | Tabulate certified enclosures of the quantiles of d at α/2 and 1 - α/2 for every output rounding boundary and every n ≤ N. Online checks then only compare the enclosure of d with table entries. Binary32 output would need certified interpolation instead. |

Saddlepoint and chi-square approximations, such as 2na d tending to chi-square with n - 1 degrees of freedom as a grows, can propose rounding cells but cannot certify them.

For Beta, conditioning on sum(log(1-x)) removes the second shape and gives an exact interval for the first. The conditional law lives on an (n-1)-dimensional surface, so evaluating it is an (n-1)-dimensional integral. Beta mean and precision are not natural parameters, so this route gives no exact interval for them.

### How far does the approach generalize?

- **Parameterizations.** Explore Gamma mean, dispersion, coefficient of variation and log coordinates, plus Beta mean, precision and logit mean. Transform the underlying enclosure before rounding. Compare profile confidence sets under one-to-one transformations with Wald intervals constructed on different scales. Dispersion 1/a, coefficient of variation 1/sqrt(a) and log a depend on the Gamma shape alone, so their profile sets are transformed shape sets. Only the Gamma mean and the Beta mean and precision need new solves.
- **Wald and sandwich inference.** Explore information matrices, standard errors, ordinary and transformed Wald curves and intervals. For IID Gamma and Beta, sums and cross-products of the canonical statistics T, (log x, x) or (log x, log(1-x)), suffice for robust covariance. At the MLE the score equations make the fitted expectation of T equal mean(T), so the meat is the sum of (T_i - mean T)(T_i - mean T)^T, and the bread is the nonrandom information matrix. Gamma needs five sums. Study cancellation when forming the centered sums, and singular cases.
- **Likelihood inference.** Compare score tests, likelihood ratios, profile intervals and Bartlett corrections. Specify each null hypothesis, nuisance treatment and calibration. Investigate higher-order and bootstrap curves separately, accounting for simulation uncertainty.
- **Beyond two parameters.** Which arguments transfer to other exponential families? Distinguish transforming a fitted mean from fitting a regression with a log link. Study existence, rank and multivariate certification before generalizing to regression.
