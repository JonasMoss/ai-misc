# Measurements

Timings on one machine: Windows x64, Core i7-12700, one thread, Zig 0.14.1 builds as in [BUILD](BUILD.md#build). They carry no correctness claims. Where outputs were compared, that is said. Other desktop programs were running; one run made while another process was busy read up to 2.5 times slower and was discarded. Expect run-to-run variation of tens of percent on the smallest and the slowest rows.

## Gamma shape function

Median ns per call over seven batches of 262,144 consecutive binary32 inputs from each starting point, including the indirect call and the output write. Measured before the three-library split; the routine did not change, and `python verify/tests/test_c.py` reprints the last row (185 ns in the latest run).

| First input bits | ns |
| --- | ---: |
| 0x10000000 | 3.25 |
| 0x38000000 | 65.99 |
| 0x3f800000 | 234.13 |
| 0x50000000 | 229.68 |

## Raw fits

`python verify/bench/bench.py '' _avx2 _reference` times cr_gamma_fit and cr_beta_fit on 70 seeded fixtures in the product, AVX2 and MPFR-only reference builds. Inputs are packed outside timing. Each time includes validation, every estimate, rounding checks and ctypes dispatch, and is the median of seven batches (three for slow calls) after a warmup. All three builds returned identical words and nearest masks on every fixture; every row was nearest in every coordinate. [Raw results](verify/results/bench.json) include the words, masks and deciding precision.

Ordinary samples are Gamma(2.5, rate 0.8) and Beta(2, 5). Adjacent alternates the two encodings just below one, which forces MPFR. Cluster draws from the 2,000 encodings below one. Wide is log-uniform over most of the exponent range.

### Binary32 to binary32

| n | Gamma | Gamma AVX2 | Gamma MPFR only | Beta | Beta AVX2 | Beta MPFR only |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1.00 µs | 1.02 µs | 2.29 ms | 0.99 µs | 0.98 µs | 80 ms |
| 10 | 1.04 µs | 1.02 µs | 3.95 ms | 1.25 µs | 1.26 µs | 119 ms |
| 100 | 1.56 µs | 1.24 µs | 3.94 ms | 1.69 µs | 1.41 µs | 113 ms |
| 1,000 | 6.60 µs | 2.95 µs | 6.11 ms | 7.56 µs | 4.23 µs | 125 ms |
| 10,000 | 58.9 µs | 20.3 µs | 25.1 ms | 66.5 µs | 32.6 µs | 163 ms |
| 100,000 | 552 µs | 193 µs | 216 ms | 680 µs | 334 µs | 559 ms |
| 1,000,000 | 5.76 ms | 1.98 ms | 2.12 s | 6.51 ms | 3.27 ms | 4.50 s |

The MPFR-only build skips the binary64 filters and, for Beta, the rectangle certificate (see [FORMATS](FORMATS.md#test-builds)); it is a control, not a product. Its Beta times show what the rectangle saves.

| Sample | n | Gamma | Gamma AVX2 | Beta | Beta AVX2 | Path |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Adjacent | 10 | 762 µs | 741 µs | 73.8 µs | 74.7 µs | MPFR, 160 bits |
| Adjacent | 1,000 | 764 µs | 743 µs | 88.5 µs | 86.2 µs | MPFR, 160 bits |
| Adjacent | 10,000 | 917 µs | 887 µs | 189 µs | 144 µs | MPFR, 160 bits |
| Cluster | 1,000 | 13.4 µs | 9.85 µs | 7.61 ms | 7.57 ms | Gamma filter, Beta MPFR |
| Cluster | 10,000 | 131 µs | 93.4 µs | 64.9 ms | 63.7 ms | Gamma filter, Beta MPFR |
| Wide | 10,000 | 57.0 µs | 20.1 µs | 68.3 µs | 33.8 µs | Filter |

The Beta clusters (alpha near 30,000, beta near 1.8) are not decided by the binary64 filter and are settled in MPFR at 160 bits. A fixture cannot measure how often real data take MPFR.

### Formats

The product build on ordinary samples, every input and output width. Binary64 output always takes MPFR. Binary64 input always takes MPFR, with one directed logarithm per distinct value.

| In → out | Gamma, n = 128 | Gamma, n = 100,000 | Beta, n = 128 | Beta, n = 100,000 |
| --- | ---: | ---: | ---: | ---: |
| 16 → 16 | 1.72 µs | 573 µs | 1.93 µs | 695 µs |
| 16 → 32 | 1.71 µs | 582 µs | 1.88 µs | 675 µs |
| 16 → 64 | 575 µs | 13.3 ms | 1.83 ms | 26.0 ms |
| 32 → 16 | 1.78 µs | 583 µs | 1.94 µs | 667 µs |
| 32 → 32 | see above | 552 µs | see above | 680 µs |
| 32 → 64 | 587 µs | 214 ms | 1.68 ms | 433 ms |
| 64 → 16 | 2.23 ms | 215 ms | 1.84 ms | 441 ms |
| 64 → 32 | 4.09 ms | 219 ms | 1.70 ms | 439 ms |
| 64 → 64 | 8.08 ms | 219 ms | 1.76 ms | 439 ms |

Binary16 to binary64 at n = 100,000 is fast only because a binary16 sample has at most 31,743 distinct positive values, counted exactly in one pass. Before the split, a 2.1 MB table of bounded binary16 logarithms did the same job in 0.49 ms for Gamma and 0.39 ms for Beta; the table was dropped with the restructure. Binary32 data with binary64 output cost one 160-bit MPFR logarithm per distinct value, the open item in the [roadmap](ROADMAP.md).

Hard cases: adjacent binary16 and binary32 samples with binary64 output took 53 µs and 1.63 ms for Gamma, 78 µs and 59 µs for Beta (n = 1,000). Gamma on the two smallest positive doubles took 6.0 ms at 160 bits. Beta on the same pair needed 2304 bits and took between 1.5 and 2.9 s across the three builds in one run.

### Fresh samples

`python verify/bench/bench.py --latency` times one call per independently drawn binary32 sample, product build. Every call was nearest in every coordinate. Slow calls move the mean; timing alone does not say which calls used MPFR. [Raw results](verify/results/latency.json).

| Model | n | Samples | Median | Mean | p99 | Maximum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Gamma | 10 | 5,000 | 1.2 µs | 18.0 µs | 2.7 µs | 4.18 ms |
| Gamma | 1,000 | 2,000 | 7.0 µs | 19.7 µs | 16.7 µs | 6.62 ms |
| Gamma | 10,000 | 500 | 60.8 µs | 63.6 µs | 116 µs | 223 µs |
| Beta | 10 | 5,000 | 1.5 µs | 4.0 µs | 2.2 µs | 1.95 ms |
| Beta | 1,000 | 2,000 | 8.5 µs | 9.4 µs | 20.0 µs | 147 µs |
| Beta | 10,000 | 500 | 86.4 µs | 88.9 µs | 157 µs | 226 µs |

## Against Newton's method

These compare implementations, not an advantage inherent to certification: the Newton fits use scalar Windows log and no vector code. Loops and fits run in C; Python only generates samples and times batches. Build the baselines with `verify/bench/build_classical.ps1` and `build_classical_beta.ps1` (pass the Zig path), then run the scripts named below.

### Gamma

[classical.c](verify/bench/classical.c) has two binary32-to-binary32 Newton fits in double: classical, and stable, which recomputes the variance and log gap around the mean when the gap is below 0.01. Both start at mean squared over the population variance and take up to 64 profile Newton steps with relative tolerance 1e-12. Neither has a rounding guarantee.

`python verify/bench/compare_nr.py --simd`: median per fit over twelve rotating batches on one fixed Gamma sample per size. All four returned identical words on these samples. [Raw results](verify/results/simd.json); [without AVX2](verify/results/classical.json).

| n | Classical | Stable | Certified | Certified AVX2 |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 215 ns | 215 ns | 385 ns | 409 ns |
| 10 | 302 ns | 309 ns | 427 ns | 416 ns |
| 100 | 553 ns | 543 ns | 971 ns | 620 ns |
| 1,000 | 3.93 µs | 3.97 µs | 6.01 µs | 2.39 µs |
| 10,000 | 39.0 µs | 39.2 µs | 56.9 µs | 19.8 µs |
| 100,000 | 393 µs | 395 µs | 586 µs | 201 µs |
| 1,000,000 | 3.98 ms | 3.99 ms | 5.69 ms | 2.02 ms |

Accuracy against the Arb reference, 200 arrays per group with lengths 2, 5, 10, 32 and 100. Each cell is failed fits / fits with a wrong parameter. Wide is log-uniform over exponents -120 to 120, tight draws from 2,000 consecutive floats from one, adjacent alternates two neighbouring floats. The stress groups are deliberately oversampled.

| Data | Classical | Stable | Certified | Certified AVX2 |
| --- | ---: | ---: | ---: | ---: |
| Gamma | 0 / 1 | 0 / 0 | 0 / 0 | 0 / 0 |
| Wide | 0 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |
| Tight | 0 / 76 | 0 / 0 | 0 / 0 | 0 / 0 |
| Adjacent | 125 / 75 | 0 / 10 | 0 / 0 | 0 / 0 |

All ten stable errors were one binary32 step in the rate.

### Beta

[classical_beta.c](verify/bench/classical_beta.c) starts from the method of moments and takes Newton steps with a shifted digamma and trigamma expansion and positivity backtracking, until both relative updates are below 1e-12 within 64 iterations.

`python verify/bench/compare_beta.py`: medians of nine rotating batches on one fixed Beta(2, 5) sample per size. [Raw results](verify/results/beta-nr.json).

| n | Newton | Certified | Certified AVX2 |
| ---: | ---: | ---: | ---: |
| 2 | 222 ns | 483 ns | 466 ns |
| 10 | 300 ns | 603 ns | 562 ns |
| 100 | 946 ns | 1.20 µs | 894 ns |
| 1,000 | 7.63 µs | 6.91 µs | 3.71 µs |
| 10,000 | 74.3 µs | 66.9 µs | 32.4 µs |
| 100,000 | 739 µs | 678 µs | 327 µs |
| 1,000,000 | 7.14 ms | 6.47 ms | 3.23 ms |

All three matched Arb on 120 ordinary Beta samples. On 78 stress fixtures Newton failed 37 times and returned no wrong answer; both certified builds matched all 78.

### univariateML

[univariateml.c](verify/bench/univariateml.c) is a bare-bones C translation of `mlgamma_` and `mlbeta_` from the R package univariateML 1.5.0: the same starting values, Newton iterations and iteration limit, with recurrence-and-asymptotic digamma and trigamma. Two deliberate changes make it stronger than the package. `mlbeta_` breaks out of its loop before updating its iterate and returns the previous one, off in about the fourth digit; the translation returns the final iterate. Both fits use the tolerance sqrt(.Machine$double.eps) instead of its fourth root. Before those changes the translation matched R bit for bit on 750 of 753 samples. Build with `verify/bench/build_univariateml.ps1`, run `python verify/bench/compare_uml.py`. [Raw results](verify/results/univariateml.json).

Medians of twelve rotating batches on one fixed sample per size, Gamma(2.5, rate 0.8) and Beta(2, 5) as in the raw-fit tables. All three returned the same words on these samples.

| n | Gamma, univariateML | Gamma | Gamma AVX2 | Beta, univariateML | Beta | Beta AVX2 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 108 ns | 387 ns | 426 ns | 865 ns | 498 ns | 472 ns |
| 10 | 187 ns | 443 ns | 434 ns | 1.24 µs | 642 ns | 628 ns |
| 100 | 479 ns | 1 µs | 662 ns | 1.99 µs | 1.3 µs | 928 ns |
| 1,000 | 3.88 µs | 6.13 µs | 2.45 µs | 8.25 µs | 7.13 µs | 3.75 µs |
| 10,000 | 40.7 µs | 61 µs | 21.2 µs | 72.2 µs | 66.4 µs | 32.6 µs |
| 100,000 | 384 µs | 574 µs | 198 µs | 733 µs | 674 µs | 325 µs |
| 1,000,000 | 3.79 ms | 5.82 ms | 2.05 ms | 7.62 ms | 6.81 ms | 3.48 ms |

Accuracy against the Arb references. The Gamma groups are those of the Gamma comparison above. Assorted shapes cycles through (0.5, 0.5), (0.05, 3), (30, 2) and (200, 300); the stress fixtures are those of the Beta comparison above.

| Data | Samples | univariateML failed / wrong | Certified failed / wrong |
| --- | ---: | ---: | ---: |
| Gamma, shapes 0.5 to 100 | 200 | 0 / 1 | 0 / 0 |
| Gamma, wide | 200 | 2 / 0 | 0 / 0 |
| Gamma, tight | 200 | 0 / 196 | 0 / 0 |
| Gamma, adjacent | 200 | 150 / 50 | 0 / 0 |
| Beta(2, 5) | 120 | 0 / 0 | 0 / 0 |
| Beta, assorted shapes | 197 | 0 / 0 | 0 / 0 |
| Beta stress fixtures | 78 | 26 / 5 | 0 / 0 |

The tight Gamma errors reach 388,973 binary32 steps. They come from the log gap log(mean x) - mean(log x), which cancels on nearly constant data; a tighter tolerance cannot recover them.

### MASS::fitdistr and nlm

`python verify/bench/compare_fitdistr.py <Rscript>` runs [fitdistr.R](verify/bench/fitdistr.R) on the ordinary samples above (R 4.5.2, MASS 7.3.65): `MASS::fitdistr` with its own Gamma start, and `stats::nlm` on the negative log-likelihood from the same start. Beta needs a start in both and gets the method of moments. [Raw results](verify/results/fitdistr.json). Relative errors are of the double estimates against the exact MLE rounded to binary32, over both parameters.

| Fit | Data | Samples | Failed | Binary32 wrong | Median relative error | 90th percentile | Maximum |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| fitdistr | Gamma, shapes 0.5 to 100 | 200 | 0 | 200 | 1.2e-5 | 0.073 | 0.50 |
| fitdistr | Beta(2, 5) | 120 | 0 | 119 | 1.7e-6 | 1.1e-3 | 6.1e-3 |
| fitdistr | Beta, assorted shapes | 197 | 8 | 189 | 7.9e-4 | 4.7e-3 | 4.3 |
| nlm | Gamma, shapes 0.5 to 100 | 200 | 0 | 197 | 6.2e-6 | 6.4e-4 | 0.50 |
| nlm | Beta(2, 5) | 120 | 0 | 102 | 3.0e-6 | 6.8e-6 | 3.0e-5 |
| nlm | Beta, assorted shapes | 197 | 0 | 188 | 4.1e-6 | 2.7e-4 | 4.3 |

The Gamma errors of 0.50 are samples of two observations: both fits return the start, m²/var(x) with the n - 1 variance, which is about half the MLE. The Beta errors above 1 are Beta(0.05, 3) samples reaching down to 1e-35, where the likelihood is nearly flat in the second shape.

## History

Before the restructure the binary32 fits were separate libraries, and earlier still every fit went through MPFR: 3.1 s for Gamma and 14 s for Beta at n = 1,000,000. Those measurements and the binary16 table timings are in the files removed from verify/results after commit eb37057.
