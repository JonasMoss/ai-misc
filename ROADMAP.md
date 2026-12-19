# Precision roadmap

Work from the smallest finite domain to the widest data and hardest rounding cells. Every row concerns both Gamma and Beta raw fits unless marked shape only. Statistics refer to the exact supplied values, not the original decimal measurements.

1. **binary16 to binary16**. Exhaust the Gamma shape function on positive finite gaps. Test subnormal, normal and overflow boundaries. Use the same rounding machinery for raw samples.
2. **binary16 to binary32 and binary32 to binary16**. Verify direct rounding in both directions. Keep the existing binary32 to binary32 path as a regression control.
3. **binary16 and binary32 to binary64**. Construct 54-bit midpoints exactly and avoid rounding the sufficient statistics first.
4. **binary64 to binary16 and binary32**. Widen the exact positive sum, enclose tiny complements and test extreme ranges.
5. **binary64 to binary64**. Combine the widest input and output. Check neighboring doubles and precision escalation.

For each stage separate the strict reference, native implementation, fallback guarantees, and optimized paths. No single-argument sweep covers all raw arrays.

## Progress

All nine pairs above now have a direct-rounding Arb reference and a native MPFR implementation for raw Gamma and Beta observations. See [mixed precision](MIXED.md) for the test scope. The 16-bit supplied-gap Gamma table is complete. The optimized scalar and AVX2 raw paths remain binary32 to binary32.

## Optimization work, easiest first

See [measurements and memory costs](MIXED_BENCH.md) for the first four items.

- [x] Benchmark the mixed native path across input and output widths. Include rare precision escalation and memory use.
- [x] Accelerate binary16 inputs using counts and rigorously bounded log tables. Compare lookup time with SIMD arithmetic.
- [x] Reuse the binary32 input filters for direct binary16 output certification. Never narrow a rounded binary32 estimate as a shortcut.
- [x] Add double-double estimates and directed MPFR checks for binary64 output from binary32 and binary16 observations.
- [ ] Accelerate binary32 log accumulation for binary64 output. Benchmark the reduction separately from the solver. The [100,000-observation baseline](results/predict64.json) took 206 ms for Gamma and 412 ms for Beta end to end.
  - [ ] Prototype a scalar range-reduced log with bounded approximation and summation error. Include Beta's log1p(-x) near both endpoints and Gamma's nearly constant samples.
  - [ ] Feed outward bounds into the existing checks. Recompute from the original observations with MPFR if the bounds are too wide. Compare output words, certification masks, fallback rates and time against the reference.
- [ ] Reduce binary64 Beta fallback time for adjacent observations. Measure prediction failures separately from accumulation and try a higher-precision Newton correction before the full search. Retain directed corner checks.
- [ ] Optimize binary64 input accumulation with exact sums and bounded logarithms, including nearly constant and extreme data.
- [ ] Extend SIMD only after differential tests and a review of the new error budgets.
- [ ] Mechanize the rounding and separation arguments, then connect them to the concrete implementations.
- [ ] Consider bfloat16 separately after the IEEE paths are stable.

## Exploratory research questions

These are possibilities to investigate. No implementation, delivery order or rounding guarantee is assumed. For each idea, distinguish the statistical target and its coverage from numerical error in evaluating it. A correctly rounded approximation can still have poor small-sample coverage.

### How much of a Schweder-Hjort confidence curve could we certify?

Gamma shape looks like a useful first experiment. With d = log(mean(x)) - mean(log(x)), define h(a) = a log(a) - log Gamma(a) - a(1+d). The profile deviance is D(a) = 2n [h(shape_mle) - h(a)]. The Wilks curve cc(a) = erf(sqrt(D(a)/2)) has its minimum at the MLE. Its 0.95 sublevel set gives the approximate 95% confidence set. Profiling out the rate requires no iterative solve per query.

| Scope | Question to investigate |
|---|---|
| One evaluation | Can we bound cancellation near the minimum and compute tiny tail probabilities directly even when cc rounds to one? |
| Any finite grid | Can one fit serve a different number of queries on each call, with independent rounding status per point? Measure shared setup, per-point cost and the cost of revisiting raw data for tighter bounds. |
| Between grid points | Can we prove branch monotonicity, enclose the minimum and bound every value between adjacent queries? Can adaptive subdivision guarantee a plotting tolerance over a specified domain? |
| Inversion | Can we certify both endpoints at arbitrary confidence levels directly from the curve, including levels near zero and one? |
| Related outputs | When does a signed root give a valid confidence distribution? Explore quantiles, densities, p-values and orientation under decreasing transformations. |

A finite grid alone says nothing about interpolation error. An enclosure over a continuum and a proof of correct rounding for every representable query are different goals. Investigate exact zeros, midpoint ties, termination and faithful fallback separately for each output.

For Gamma mean mu, try reusing the inverse shape equation with gap d + r - 1 - log(r), where r = mean(x)/mu. Carry an enclosure of the modified gap into the solve. Compare this with constrained fits for Beta mean and precision.

### How far does the approach generalize?

- **Parameterizations.** Explore Gamma mean, dispersion, coefficient of variation and log coordinates, plus Beta mean, precision and logit mean. Transform the underlying enclosure before rounding. Compare profile confidence sets under one-to-one transformations with Wald intervals constructed on different scales.
- **Wald and sandwich inference.** Explore information matrices, standard errors, ordinary and transformed Wald curves and intervals. For IID Gamma and Beta, test whether sums and cross-products of the two canonical statistics suffice for robust covariance. Study cancellation and singular cases.
- **Likelihood inference.** Compare score tests, likelihood ratios, profile intervals and Bartlett corrections. Specify each null hypothesis, nuisance treatment and calibration. Investigate higher-order and bootstrap curves separately, accounting for simulation uncertainty.
- **Beyond two parameters.** Which arguments transfer to other exponential families? Distinguish transforming a fitted mean from fitting a regression with a log link. Study existence, rank and multivariate certification before generalizing to regression.
