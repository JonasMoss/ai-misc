# Gamma research milestone

Local tag gamma-v0.1.0 records the scalar and AVX2 implementations, benchmarks and validation artifacts before work on the raw Beta fit.

| Entry point | Scope | Evidence |
| --- | --- | --- |
| cr_gamma_shape_f32 | Exact positive finite binary32 log gap | [Full input sweep and analytical tails](README.md) for the tested build |
| cr_gamma_fit_f32 | Raw positive nonconstant binary32 data | [Hand error argument](FIT.md), Arb comparisons and MPFR fallback tests |

Both APIs are experimental. The second API reports per-parameter nearest-rounding flags. A clear bit on success means only faithful rounding is established. The shape-only sweep does not cover arbitrary datasets. Neither API has a machine-checked end-to-end proof. No claim of universal nearest rounding for the raw fit is made.

The milestone rerun checked all 13,937 archived ranges, 11,331 sampled reference decisions, 30,132 C shape comparisons, 108 raw reference fits, 159 C fits, nine forced-fallback cases, and 1,001 scalar plus 1,001 AVX2 comparisons with the MPFR-only path. Alignment and invalid-input tests passed. This rerun audited archived counts rather than repeating the full sweep.

For build commands and example calls see [FIT.md](FIT.md). For timing fixtures and limitations see [BENCH.md](BENCH.md). Keep the DLLs with their runtime dependencies. Binaries and dependencies are excluded from Git.
