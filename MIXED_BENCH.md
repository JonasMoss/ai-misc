# Mixed precision measurements

Single-threaded Windows x64, 100,000 observations generated with a fixed seed and stored in binary16. Times include validation, accumulation, fitting and rounding through ctypes. Packing is outside timing. Each entry is the median of three or five batches. CPU frequency and system load varied between runs.

| Model | Output | Original MPFR (ms) | Optimized (ms) |
|---|---|---:|---:|
| Gamma | f16 | 207.54 | 0.398 |
| Gamma | f32 | 211.36 | 0.406 |
| Gamma | f64 | 229.79 | 14.97 |
| Beta | f16 | 742.62 | 0.397 |
| Beta | f32 | 878.65 | 0.398 |
| Beta | f64 | 1400.98 | 732.50 |

All 34 pairs in the [raw measurements](results/mixed-speed.json) agree on output words and nearest masks. They include every width combination, repeats, distinct inputs and difficult samples. The adjacent binary64 Gamma sample needed 384 bits. Beta on the two smallest positive doubles needed 2304 bits. Fast timings do not predict fallback cost.

A separate back-to-back run compared the full f16 to f32 fit with the specialized AVX2 f32 fit on the same observations widened exactly before timing. Gamma took 192 vs 196 microseconds and Beta took 187 vs 289 microseconds. Both matched on bits and flags. This measures whole fits, including differences in input bandwidth. The small Gamma difference is too close to call.

## Reproduce

Build as in [MIXED.md](MIXED.md). The reference DLL disables both new shortcuts and serves as a reproducible control for the original baseline from commit 169005a. Each benchmark writes JSON under build. The AVX2 comparison also requires both specialized builds and an AVX2 CPU.

    python tools/bench_mixed.py mixed_reference
    python tools/bench_mixed.py mixed
    python tools/bench_half_avx2.py

## Storage and error bounds

The shared table has 31,743 positive finite half values and 15,359 Beta complements. Its payload is 753,632 bytes. On x64 the optional histogram adds 248 KiB for Gamma or 120 KiB for Beta per simultaneous call. These are array sizes, excluding caller buffers, allocator overhead, stack and MPFR workspace. Below twice the bin count or if allocation fails, the code streams the same integer contributions.

For each t, Arb isolates the integer floor of (12 - log(t)) times 2^112 at both 224 and 384 bits during the build. Each limb sum fits in 128 bits because it contains at most SIZE_MAX unsigned 64-bit terms. The exact sum of half observations in units of 2^-24 needs at most 104 bits. Beta's sum of squared units needs at most 112 bits.

Adding n to the combined floor sum gives an upper bound before scaling. Subtraction from 12n reverses endpoints. The first MPFR pass uses directed arithmetic on these bounds. Subsequent passes recompute logs from the observations.

For the binary64 filter, each nonnegative limb sum converts through two rounded 64-bit pieces and one addition. Power-of-two scaling is exact. With u = 2^-53, combining the two sums, converting n and dividing costs less than 10u relative error. The scaled quotient is below 29, so subtracting from 12 gives less than 320u absolute error including table truncation. This fits the existing Gamma gap and Beta score allowances in [FIT.md](FIT.md) and [BETA.md](BETA.md). Binary32 inputs use the existing log approximation with at most 32 sequential terms per leaf and fewer than 64 pairwise levels.

The filter checks both boundaries in the destination format. For half values the upward spacing is 2^(max(1,e)-25) for biased exponent e. The downward spacing halves at powers of two above the smallest normal. These midpoints are exact in binary64. Uncertain comparisons fall through to MPFR. These arguments and differential tests are not a mechanical verification.
