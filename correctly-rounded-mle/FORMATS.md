# Formats and the shared search

Both fits take n packed little-endian IEEE words of 16, 32 or 64 bits and round each estimate to 16, 32 or 64 bits, all nine pairs through one interface ([cr_gamma.h](include/cr_gamma.h), [cr_beta.h](include/cr_beta.h)). This document covers what the two have in common: how formats are read, the [rounding-cell search](src/common/search.h), grouping of equal observations, the precision budgets, the binary64-output prediction for Gamma and the test builds. The model-specific arguments are in [GAMMA](GAMMA.md#native-raw-data-fit) and [BETA](BETA.md#native-raw-data-fit). Timings are in [BENCH](BENCH.md).

## Try it

After `./build.ps1`, from the repository root: model, input width, output width, observations.

    python verify/tests/cr.py gamma 16 16 1 4
    python verify/tests/cr.py gamma 32 64 1 4
    python verify/tests/cr.py beta 64 64 .125 .25 .5 .75
    python verify/tests/cr.py gamma 64 64 --hex 0x3ff0000000000000 0x3ff0000000000001

Decimal text passes through Python binary64 before conversion to the input format; use --hex, or fit_words in [cr.py](verify/tests/cr.py), for exact encodings. Input quantization can create endpoints or a constant sample. The estimator treats the stored input as exact and does not undo earlier rounding.

The result's bits array holds zero-extended output encodings in shape, rate, scale or alpha, beta order. Bit i of nearest certifies nearest rounding of output i; if clear, output i is faithful, counting zero and +infinity as enclosing values. precision is 53 when the binary64 filter decided, otherwise the MPFR pass that did.

## Binary16 data

Every binary16 value is exactly a binary32 value, so binary16 data take the same binary64 filter as binary32 data, read exactly into binary64, and the filter budgets of [GAMMA](GAMMA.md#binary64-first-pass) and [BETA](BETA.md#binary64-score-filter) apply unchanged. Only the output format changes which midpoints are tested. No table is involved. An earlier version accumulated binary16 logs from a 753 KB generated table. For binary32 output from 100,000 binary16 values it took 192 µs for Gamma and 187 µs for Beta, against 196 and 289 µs for the AVX2 binary32 fit on the same values widened: a wash for Gamma, a third faster for Beta. The table's real gain was binary64 output from large binary16 samples, where its sums replaced a directed log per distinct value on the first MPFR pass; that case is now slower ([BENCH](BENCH.md#formats)).

## Exact boundaries

For fraction width f, the exact value of a positive encoding is N times 2^e with an integer significand N, including the implicit bit for normal values. The midpoint immediately above it is (2N+1) times 2^(e-1), also at a binade transition, and at the largest finite value this is the overflow threshold. For binary64 this needs up to 54 bits and a lower exponent of -1075. The native code builds it from integers directly in MPFR, exactly at every pass precision. The Arb reference uses exact fractions. There is no intermediate rounding to another format.

| Format | Minimum positive value | Positive sum bits for n < 2^64 |
| --- | --- | ---: |
| binary16 | 2^-24 | 104 |
| binary32 | 2^-149 | 341 |
| binary64 | 2^-1074 | 2162 |

The Gamma sum always has 2162 bits: each binary64 sum is below 2^1088 and a multiple of 2^-1074. Beta uses directed log1p(-x) so that 1-x is never rounded to one first. The lower log and its successor bound the exact log when downward rounding was inexact. Division and accumulation are directed. Each pass starts again from the data.

## The search

For each estimate, a binary search over the encodings from zero to +infinity tests the sign of a strictly monotone residual at midpoints. Strict signs at both midpoints of the final cell certify nearest. An undecided midpoint sends the fit to the next pass. On the last pass (8192 bits for Gamma, 32768 for Beta) the two neighbouring encodings are tested instead: strict signs there certify that both are faithful, and the even one is returned with its nearest bit clear. Zero and +infinity need no test: the estimate is positive and finite.

## Grouping

The MPFR passes cost one directed logarithm per observation, so equal observations are grouped. A [128-slot table](src/common/group.h) on the stack counts equal words; a different word in the same slot adds the old group with its count. Every observation is added exactly once whatever the collisions, so only speed depends on the data. Binary16 samples of at least 2 × 31,744 observations are instead counted exactly, one 64-bit counter per encoding, in 254 KB from the GMP allocator that MPFR uses. Count times value needs at most 64 + 53 bits, below every pass precision, and logs are multiplied by counts with directed rounding.

## Conservative fallback budgets

The arguments in [GAMMA.md](GAMMA.md#why-the-mpfr-fallback-stops) and [BETA.md](BETA.md#why-the-final-precision-has-headroom) apply with the bounds below, for every format pair. These are hand estimates under the [common assumptions](CLAIMS.md#kinds-of-evidence), not a machine-checked proof.

* Gamma uses up to 8192 bits. At a finite threshold z, the three arguments z, zm and m/z lie between 2^-2149 and 2^2099. The product of the sum and threshold needs at most 2216 significant bits. At the final precision it is exact. Adjacent finite endpoint and midpoint arguments differ by at least 2^-55 times the larger one. Integrating the bound -G'(q) ≥ 1/(2q²) gives score separation at least 2^-2155. Directed relative errors below 2^-8190, even allowing 2^64 accumulated terms, score components below 2^2152 in magnitude, and the derivative bound for a rounded threshold, leave absolute errors below 2^-5900.
* Beta uses up to 32768 bits. For x between 2^-1075 and 2^1024, the equal-score y lies in [2^-1077,2^2101]. Integrate the trigamma lower bounds 1/t² on the left and 1/t on the right. Both mean logs lie between -745 and zero. The exponent splits in the inner search shrink this bracket to a ratio below four in at most 13 steps. The [Beta variance argument](BETA.md#why-the-final-precision-has-headroom) gives m and 1-m above 2^-3179, variance above 2^-5284, gradient 1-norm below 2^6315 and trigamma ratio below 2^4254. Hence the common score slope has magnitude above 2^-16900. Each finite neighbor is separated from the midpoint by a score difference above 2^-18000. Lean proves the weaker 2^-22300 by another route, together with this y bracket (`y_bracket`, `beta_sep_data`, see [BETA](BETA.md#why-the-final-precision-has-headroom)), for x values at least 2^-1129 apart. At the last precision additions of the two arguments have error below 2^-30660, and trigamma is below 2^2158 on the bracket. Even after allowing for the exponent splits and the rounded bisections, a final inconclusive trial implies a common score of magnitude below 2^-28000. Thus adjacent finite endpoints should resolve. The high caps are safety margins, not typical observed precisions.

## Binary64 output prediction

[Gamma predictor](src/gamma/predict.h)

On the first 160-bit pass with binary16 or binary32 input and binary64 output, Gamma uses a binary64 Newton iteration followed by a correction computed from a high-precision residual and approximate slopes. TwoSum retains the correction as a double-double prediction. It checks both exact midpoints of each proposed shape, rate and scale with the directed residual test. Accuracy of the prediction affects speed only; any failed test runs the full search with the same statistics.

Beta needs no separate predictor: its [rectangle step](BETA.md#rounding-argument) runs on every pass and every format pair.

## Test builds

`./build.ps1 -Test` adds builds that are for tests only. [hooks.h](src/common/hooks.h) defines the switches.

| Build | What differs |
| --- | --- |
| cr_gamma_reference, cr_beta_reference | No binary64 filter, no prediction, no Beta rectangle: the directed MPFR search alone decides |
| cr_gamma_ties, cr_beta_ties | As reference, and every nearest decision is replaced by the faithful answer the last pass gives for a tie: the even one of the two enclosing encodings |
| gamma_harness, beta_harness | Run the last pass on manufactured score bounds with an exact root at a midpoint, so that the real undecided-midpoint branch runs |
| shape_harness | Batch driver and independent residual filter for the exhaustive shape scan |

The tie builds test every caller of the faithful answer; the harnesses test the branch that produces it. Neither simulates the cost of reaching the last pass.

## Validation

[test_mixed.py](verify/tests/test_mixed.py) compares 117 native fits across the nine pairs with the [Arb reference](verify/reference/strict.py), including adjacent values, subnormals and overflow, and checks the tie builds' faithful answers against Arb signs for every model and output format. The two smallest positive binary64 observations with binary64 Beta output need 2304 MPFR bits and 2048 Arb bits; both return positive infinity for the second shape. No fixture needs the maximum budgets. [test_fast.py](verify/tests/test_fast.py) compares the product and AVX2 builds with the reference build for binary16 and binary32 data and every output width, and [test_predict64.py](verify/tests/test_predict64.py) checks 80 binary64 outputs against Arb.
