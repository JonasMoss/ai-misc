# Measurements

Timings on one machine, a Windows x64 Core i7-12700. They carry no correctness claims; comparisons of output bits against references are noted where they were made. Build as in the [README](README.md#build).

## Gamma shape function

Single-thread median elapsed times in ns per call on an i7-12700, seven batches of 262,144 consecutive inputs per starting point, including indirect call and output write:

| First input bits | ns |
| --- | ---: |
| 0x10000000 | 3.25 |
| 0x38000000 | 65.99 |
| 0x3f800000 | 234.13 |
| 0x50000000 | 229.68 |

## Raw Gamma fit

Windows x64, Core i7-12700, Zig 0.14.1, one thread, binary32 input arrays prebuilt in Python. Each time includes validation, all three estimates, rounding checks and ctypes dispatch. Array generation and Python conversion are excluded. The [baseline](verify/results/fit-baseline.json) is the original DLL at 1f8518d. The [optimized results](verify/results/fit-optimized.json) include output bytes for comparison. All 14 fixtures match byte for byte including the rounding flags.

| Gamma observations | Original | Optimized | Ratio |
|---:|---:|---:|---:|
| 2 | 3.126 ms | 1.00 µs | 3132× |
| 10 | 2.484 ms | 1.09 µs | 2275× |
| 100 | 3.680 ms | 1.64 µs | 2245× |
| 1,000 | 6.695 ms | 6.73 µs | 994× |
| 10,000 | 34.45 ms | 58.0 µs | 594× |
| 100,000 | 329.3 ms | 570 µs | 578× |
| 1,000,000 | 3.114 s | 5.63 ms | 553× |

These are repeated measurements of one deterministic Gamma(shape 2.5, scale 1.25) array per size. Medians of 7 batches or 3 for slow calls, after warmup. Ratios use unrounded medians. The smallest times are sensitive to call overhead.

At n=10,000, log-uniform data took 58.8 µs and a tight random cluster took 133 µs. Alternating 1 and the next float hit the MPFR path, taking 807 µs versus 34.05 ms originally. At n=10 this last case was slightly slower (674 versus 654 µs).

### Fresh datasets

[Latency run](verify/results/fit-latency.json) times a single call on each independently generated sample. All nearest masks were 7. Slow calls affect the average. Timing alone does not identify which calls used MPFR.

| n | Samples | Median | Mean | p99 | Maximum |
|---:|---:|---:|---:|---:|---:|
| 10 | 5,000 | 1.2 µs | 14.1 µs | 3.5 µs | 3.75 ms |
| 1,000 | 2,000 | 7.1 µs | 18.2 µs | 15.6 µs | 5.75 ms |
| 10,000 | 500 | 58.6 µs | 60.2 µs | 90.7 µs | 213 µs |

### Reproduce

Run from the repository root:

    python tools/test_fit_c.py
    python tools/test_fast.py
    python tools/bench_fit.py fit
    python tools/bench_fit.py mpfr_only
    python tools/bench_latency.py

The mpfr_only variant includes the new grouped log accumulator. To reproduce the historical baseline build 1f8518d in a separate checkout and copy its fit.dll to build/baseline.dll before running python tools/bench_fit.py baseline. The latency script updates the tracked latency file.

### Paired native C comparison

Run tools/build_classical.ps1 with the Zig path, then python tools/compare_nr.py with the reference dependencies installed. See [C source](verify/tests/classical.c) and [raw results](verify/results/classical.json). Both Newton variants use double work variables and Windows UCRT log. They start at mean squared divided by the population variance, and apply up to 64 profile Newton steps with relative step tolerance 1e-12, halving the current shape if a proposal is nonpositive. Rate and scale are formed before conversion to binary32. The stable variant recomputes the variance and log gap around the mean when the gap is below 0.01 or the variance is nonpositive. Neither Newton variant provides a rounding guarantee.

Median per fit across nine batches on one fixed Gamma sample per size, with rotating order and both loops and fits in C. Python generates samples and times batches. Unlike the earlier benchmark there is no ctypes dispatch per individual fit. All three output bit patterns matched across algorithms for each timing fixture.

| n | Classical NR | Stable NR | Certified |
|---:|---:|---:|---:|
| 2 | 215 ns | 209 ns | 383 ns |
| 10 | 304 ns | 318 ns | 421 ns |
| 100 | 545 ns | 561 ns | 961 ns |
| 1,000 | 4.00 µs | 4.06 µs | 6.02 µs |
| 10,000 | 40.7 µs | 40.8 µs | 59.1 µs |
| 100,000 | 400 µs | 398 µs | 564 µs |
| 1,000,000 | 4.00 ms | 4.05 ms | 5.61 ms |

Separate accuracy samples use 200 arrays per group, lengths 2, 5, 10, 32 and 100. Each cell counts failures / completed fits with any parameter differing from the Arb reference. Wide means log-uniform across exponents -120 to 120. Tight means sampled from 2,000 consecutive floats starting at one. Adjacent alternates two neighboring positive normal floats. These stress groups are deliberately oversampled.

| Data | Classical NR | Stable NR | Certified |
|---|---:|---:|---:|
| Gamma | 0 / 1 | 0 / 0 | 0 / 0 |
| Wide | 0 / 0 | 0 / 0 | 0 / 0 |
| Tight | 0 / 76 | 0 / 0 | 0 / 0 |
| Adjacent | 125 / 75 | 0 / 10 | 0 / 0 |

Arrays in the JSON use shape, rate, scale order. Distances count representable binary32 steps. All ten stable discrepancies were one step in rate. No timing claim about the stress groups follows from the fixed Gamma timings.

### AVX2 vs scalar (same-run comparison)

Use python tools/compare_nr.py --simd after building both fit and classical libraries. Twelve rotating-order native batches per fixture. [Raw results](verify/results/simd.json). All four algorithms returned identical output bits on these fixed timing samples. The two Newton methods here use scalar Windows log. This compares implementations, not an intrinsic advantage of certification.

| n | Classical NR | Stable NR | Scalar certified | AVX2 certified |
|---:|---:|---:|---:|---:|
| 2 | 212 ns | 210 ns | 380 ns | 401 ns |
| 10 | 310 ns | 315 ns | 429 ns | 422 ns |
| 100 | 541 ns | 552 ns | 958 ns | 620 ns |
| 1,000 | 3.99 µs | 4.06 µs | 5.97 µs | 2.36 µs |
| 10,000 | 40.1 µs | 40.1 µs | 57.3 µs | 19.8 µs |
| 100,000 | 395 µs | 395 µs | 561 µs | 195 µs |
| 1,000,000 | 4.01 ms | 3.99 ms | 5.65 ms | 1.93 ms |

The AVX2 results matched Arb on all 800 accuracy samples described above. Run python tools/test_fast.py --simd for 1,001 comparisons to MPFR-only and python tools/test_avx2.py for alignment, vector tails, subnormals and invalid data. Slow-path performance is data dependent.

## Beta fits

Single-thread Windows x64 on the i7-12700. Times include native validation and rounding checks for both shapes plus ctypes dispatch. Inputs were prebuilt. Each row uses one seeded Beta(2,5) array. Medians of seven batches after a warmup, or three when warmup exceeded 80 ms. Binaries were timed separately. All ten fixed samples including the stress tests matched the original output bytes and nearest flags. [Full timings](verify/results/beta-speed.json).

| n | Original MPFR | Scalar filter | AVX2 filter |
|---:|---:|---:|---:|
| 2 | 15.07 ms | 2.51 µs | 2.65 µs |
| 10 | 18.05 ms | 3.17 µs | 2.89 µs |
| 100 | 20.71 ms | 4.45 µs | 3.84 µs |
| 1,000 | 26.36 ms | 19.2 µs | 13.3 µs |
| 10,000 | 144.6 ms | 161 µs | 110 µs |
| 100,000 | 1.375 s | 1.586 ms | 1.083 ms |
| 1,000,000 | 14.05 s | 15.73 ms | 11.04 ms |

At n=1,000 alternating 0.5 and the next float took 514 µs with AVX2 versus 12.55 ms originally. Log-uniform inputs between 2^-145 and 2^-1 took 13.8 µs versus 58.9 ms. A single fixture cannot characterize fallback frequency.

Paired fresh samples (scalar called first) produced identical nearest answers on 900 arrays. The AVX2 median at n=10 was 3.50 µs across 500 samples but one call took 17.46 ms, bringing the average to 38.5 µs. At n=1,000 and 10,000 the medians were 13.9 and 109.1 µs across 300 and 100 samples respectively. These measurements include scheduler noise. No fallback count is inferred from elapsed time.

Run python tools/bench_beta.py beta beta_avx2 beta_mpfr and python tools/test_beta_fast.py. The latter compares both fast paths with MPFR and Arb on 198 samples and runs the fresh-sample latency test. To reproduce the historical baseline build 9d5bab0 separately and copy its beta.dll to build/beta_original.dll before running python tools/bench_beta.py beta_original. The current MPFR-only build groups two-valued samples while that baseline did not.

### Native Beta Newton comparison

[Classical implementation](verify/tests/classical_beta.c) uses double-precision moment starts and sums, scalar Windows log, a shifted digamma/trigamma expansion and Newton steps with positivity backtracking. Both relative updates must be at most 1e-12 within 64 iterations. All estimators consume the same raw binary32 arrays. [Measurements](verify/results/beta-nr.json) are medians of nine rotating native batches, single-threaded on the i7-12700. These are fixed seeded Beta(2,5) inputs. The absolute timings vary between runs.

| n | Scalar Newton | Certified scalar | Certified AVX2 |
| ---: | ---: | ---: | ---: |
| 2 | 218 ns | 484 ns | 459 ns |
| 10 | 307 ns | 602 ns | 586 ns |
| 100 | 962 ns | 1.17 µs | 831 ns |
| 1,000 | 14.0 µs | 6.65 µs | 6.79 µs |
| 10,000 | 163 µs | 160 µs | 109 µs |
| 100,000 | 2.86 ms | 1.57 ms | 1.06 ms |
| 1,000,000 | 15.48 ms | 15.96 ms | 10.77 ms |

All three matched Arb on 120 separate ordinary Beta samples. On the 78 stress fixtures, Newton returned 41 matching fits and 37 failures. Both certified methods matched all 78. These are implementation comparisons against scalar Newton, not a speed advantage inherent to certification. To rerun after the Beta build, use tools/build_classical_beta.ps1 with the Zig executable path, then python tools/compare_beta.py with python-flint installed.

## Mixed precision

Single-threaded Windows x64, 100,000 observations generated with a fixed seed and stored in binary16. Times include validation, accumulation, fitting and rounding through ctypes. Packing is outside timing. Each entry is the median of three or five batches. CPU frequency and system load varied between runs.

| Model | Output | Original MPFR (ms) | Optimized (ms) |
|---|---|---:|---:|
| Gamma | f16 | 207.54 | 0.398 |
| Gamma | f32 | 211.36 | 0.406 |
| Gamma | f64 | 229.79 | 14.97 |
| Beta | f16 | 742.62 | 0.397 |
| Beta | f32 | 878.65 | 0.398 |
| Beta | f64 | 1400.98 | 732.50 |

All 34 pairs in the [raw measurements](verify/results/mixed-speed.json) agree on output words and nearest masks. They include every width combination, repeats, distinct inputs and difficult samples. The adjacent binary64 Gamma sample needed 384 bits. Beta on the two smallest positive doubles needed 2304 bits. Fast timings do not predict fallback cost.

A separate back-to-back run compared the full f16 to f32 fit with the specialized AVX2 f32 fit on the same observations widened exactly before timing. Gamma took 192 vs 196 microseconds and Beta took 187 vs 289 microseconds. Both matched on bits and flags. This measures whole fits, including differences in input bandwidth. The small Gamma difference is too close to call.

### Reproduce

The reference DLL disables both new shortcuts and serves as a reproducible control for the original baseline from commit 169005a. Each benchmark writes JSON under build. The AVX2 comparison also requires both specialized builds and an AVX2 CPU.

    python tools/bench_mixed.py mixed_reference
    python tools/bench_mixed.py mixed
    python tools/bench_half_avx2.py

### Binary64 output prediction

[Raw timings](verify/results/predict64.json)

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
