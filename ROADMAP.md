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
