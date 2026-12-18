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

## Binary64 output update

[Predictor](src/predict64.h) ? [Raw timings](results/predict64.json)

On the first 160-bit pass with binary16 or binary32 input, the solver uses a binary64 Newton iteration followed by a correction computed from a high-precision residual and approximate slopes. TwoSum retains the correction as a double-double prediction. The iteration itself uses ordinary doubles. Accuracy of the prediction affects speed only.

Gamma checks both exact midpoints for each proposed shape, rate and scale with the directed residual test. Beta tries lower and upper points by scaling both corrected coordinates by 1 minus or plus 2^-74. That radius is a heuristic. MPFR checks the actual points for strict ordering and containment between exact rounding midpoints. The lower corner needs positive lower bounds on both scores and the upper corner needs negative upper bounds. Each score increases in the other coordinate, so these signs hold across the corresponding faces. Existence inside follows by the rectangle argument in [BETA.md](BETA.md), and strict concavity gives uniqueness.

Any failed test restarts the full midpoint search with the original statistics. Precision still reports the MPFR pass. Binary64 inputs retain the original search.

| Input and sample size | Gamma to f64 (ms) | Beta to f64 (ms) |
|---|---:|---:|
| f16, 128 | 0.289 | 0.225 |
| f16, 100,000 | 0.486 | 0.385 |
| f32, 128 | 0.611 | 0.788 |
| f32, 100,000 | 206.3 | 411.9 |

The earlier f16 measurements above predate this predictor. These separate runs have variable CPU load. The two adjacent values starting at 0.5 took 121 ms and 132 ms for Beta with f16 and f32 input respectively. Large f32 arrays still require directed MPFR logarithms per observation.

Rebuild mixed.dll and its controls, then run the following from the repository root. The benchmark compares all 16 output vectors and masks with the unfiltered DLL. The additional Arb test covers 80 samples from adjacent encodings to widely dispersed observations.

    python tools/test_predict64.py
    python tools/bench_predict64.py
