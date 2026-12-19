# Mixed precision

[Roadmap](ROADMAP.md) · [Native API](include/cr_mixed.h) · [Implementation](src/mixed.c) · [Arb reference](reference/strict.py)

Input and output can independently be 16, 32 or 64. Every pair uses the same native MPFR engine. The 16 to 16, 16 to 32 and 32 to 16 paths first try a binary64 filter. A precision of 53 means this filter certified all coordinates. For binary64 outputs from 16- or 32-bit inputs, a double-double prediction is checked at 160 bits before falling back to the full search. The [table accumulation](#binary16-table-accumulation) and [binary64 prediction](#binary64-output-prediction) sections justify these shortcuts. Timings are in [BENCH.md](BENCH.md#mixed-precision). The existing specialized binary32 scalar and AVX2 libraries are unchanged at the API level.

## Try it

From the repository root after the [build](README.md#build), supply model, input width, output width, and observations.

    python tools/mixed.py gamma 16 16 1 4
    python tools/mixed.py gamma 32 64 1 4
    python tools/mixed.py beta 64 64 .125 .25 .5 .75
    python tools/mixed.py gamma 64 64 --hex 0x3ff0000000000000 0x3ff0000000000001

Decimal text passes through Python binary64 before conversion to the chosen input format. Use --hex or fit_words for exact encodings. Input quantization can create endpoints or a constant sample. The estimator treats the stored input as exact. It does not undo prior measurement rounding.

In C, pass consecutive little-endian words of the selected input width and an observation count. The library assumes IEEE formats. This example uses binary32 encodings of 1 and 4.

    #include "cr_mixed.h"
    const uint32_t x[] = {0x3f800000, 0x40800000};
    cr_mixed_result r;
    int status = cr_fit_mixed(MIX_GAMMA, x, 2, 32, 64, &r);

Read r only on MIX_OK. Its bits array contains zero-extended IEEE output encodings in shape/rate/scale or alpha/beta order. Bit i in nearest certifies the nearest rounding of output i. If clear, the returned value is faithful. The endpoints include zero and infinity. The precision field is the final working precision of the comparison pass. MIX_INVALID and MIX_CONSTANT reject invalid and degenerate samples. MIX_UNRESOLVED is a defensive exit if the last bracketing test fails. This library does not depend on the shape lookup table.

## Test builds

The normal DLL is build/mixed.dll. The test-only mixed_tie.dll deliberately suppresses selected decisions when the neighbors bracket the target. Its tests exercise the even-neighbor choice and check faithfulness with Arb. They do not simulate the cost of exhausting every precision tier.

## Why the precision changes matter

For fraction width f, the exact value is N times 2^e with an integer significand N including the implicit bit for normal values. The midpoint immediately above it is (2N+1) times 2^(e-1), also at a binade transition and overflow. For binary64 this needs up to 54 bits and a lower exponent of -1075. The native code constructs it with integers directly in MPFR. The Arb path uses exact fractions. There is no intermediate rounding to another output format.

| Format | Minimum positive value | Positive sum bits for n < 2^64 |
| --- | --- | ---: |
| binary16 | 2^-24 | 104 |
| binary32 | 2^-149 | 341 |
| binary64 | 2^-1074 | 2162 |

The native Gamma sum always has 2162 bits. Each binary64 sum is below 2^1088 and a multiple of 2^-1074. Beta uses directed log1p(-x) so that 1-x is never rounded to one first. The lower log and its successor bound the exact log when downward rounding was inexact. Division and accumulation are directed. Each precision pass starts again from the data.

### Conservative fallback budgets

The arguments in [GAMMA.md](GAMMA.md#why-the-mpfr-fallback-stops) and [BETA.md](BETA.md#why-the-final-precision-has-headroom) apply with wider bounds. The following are hand estimates under the [common assumptions](CLAIMS.md#kinds-of-evidence), not a machine-checked proof.

* Gamma uses up to 8192 bits. At a finite threshold z, the three arguments z, zm and m/z lie between 2^-2149 and 2^2099. The product of the sum and threshold needs at most 2216 significant bits. At the final precision it is exact. Adjacent finite endpoint and midpoint arguments differ by at least 2^-55 times the larger one. Integrating the bound -G'(q) ≥ 1/(2q²) gives score separation at least 2^-2155. Directed relative errors below 2^-8190, even allowing 2^64 accumulated terms, score components below 2^2152 in magnitude, and the derivative bound for a rounded threshold, leave absolute errors below 2^-5900.
* Beta uses up to 32768 bits. For x between 2^-1075 and 2^1024, the equal-score y lies in [2^-1077,2^2101]. Integrate the trigamma lower bounds 1/t² on the left and 1/t on the right. Both mean logs lie between -745 and zero. The exponent splits in the inner search shrink this bracket to a ratio below four in at most 13 steps. The [Beta variance argument](BETA.md) gives m and 1-m above 2^-3179, variance above 2^-5284, gradient 1-norm below 2^6315 and trigamma ratio below 2^4254. Hence the common score slope has magnitude above 2^-16900. Each finite neighbor is separated from the midpoint by a score difference above 2^-18000. At the last precision additions of the two arguments have error below 2^-30660, and trigamma is below 2^2158 on the bracket. Even after allowing for the exponent splits and the rounded bisections, a final inconclusive trial implies a common score of magnitude below 2^-28000. Thus adjacent finite endpoints should resolve. The high caps are safety margins, not typical observed precisions.

## Binary16 table accumulation

The shared table has 31,743 positive finite half values and 15,359 Beta complements. Its payload is 753,632 bytes. On x64 the optional histogram adds 248 KiB for Gamma or 120 KiB for Beta per simultaneous call. These are array sizes, excluding caller buffers, allocator overhead, stack and MPFR workspace. Below twice the bin count or if allocation fails, the code streams the same integer contributions.

For each t, Arb isolates the integer floor of (12 - log(t)) times 2^112 at both 224 and 384 bits during the build. Each limb sum fits in 128 bits because it contains at most SIZE_MAX unsigned 64-bit terms. The exact sum of half observations in units of 2^-24 needs at most 104 bits. Beta's sum of squared units needs at most 112 bits.

Adding n to the combined floor sum gives an upper bound before scaling. Subtraction from 12n reverses endpoints. The first MPFR pass uses directed arithmetic on these bounds. Subsequent passes recompute logs from the observations.

For the binary64 filter, each nonnegative limb sum converts through two rounded 64-bit pieces and one addition. Power-of-two scaling is exact. With u = 2^-53, combining the two sums, converting n and dividing costs less than 10u relative error. The scaled quotient is below 29, so subtracting from 12 gives less than 320u absolute error including table truncation. This fits the existing Gamma gap and Beta score allowances in [GAMMA.md](GAMMA.md#binary64-first-pass) and [BETA.md](BETA.md#binary64-score-filter). Binary32 inputs use the existing log approximation with at most 32 sequential terms per leaf and fewer than 64 pairwise levels.

The filter checks both boundaries in the destination format. For half values the upward spacing is 2^(max(1,e)-25) for biased exponent e. The downward spacing halves at powers of two above the smallest normal. These midpoints are exact in binary64. Uncertain comparisons fall through to MPFR. These arguments and differential tests are not a mechanical verification.

## Binary64 output prediction

[Predictor](src/predict64.h)

On the first 160-bit pass with binary16 or binary32 input, the solver uses a binary64 Newton iteration followed by a correction computed from a high-precision residual and approximate slopes. TwoSum retains the correction as a double-double prediction. The iteration itself uses ordinary doubles. Accuracy of the prediction affects speed only.

Gamma checks both exact midpoints for each proposed shape, rate and scale with the directed residual test. Beta tries lower and upper points by scaling both corrected coordinates by 1 minus or plus 2^-74. That radius is a heuristic. MPFR checks the actual points for strict ordering and containment between exact rounding midpoints. The lower corner needs positive lower bounds on both scores and the upper corner needs negative upper bounds. Each score increases in the other coordinate, so these signs hold across the corresponding faces. Existence inside follows by the rectangle argument in [BETA.md](BETA.md), and strict concavity gives uniqueness.

Any failed test restarts the full midpoint search with the original statistics. Precision still reports the MPFR pass. Binary64 inputs retain the original search.

## Gamma shape table for a supplied binary16 gap

Run python reference/shape16.py 0x0e00. The standalone lookup needs only Python's standard library and [the 63,486-byte table](results/shape16.bin). Entry k-1 is a little-endian uint16 containing the rounded shape for positive finite binary16 gap word k. Zero, negative, infinite and NaN inputs are excluded.

[Generation](reference/table16.py) uses strict midpoint signs at 128 bits and rechecks every cell at 256 bits, including monotonicity and overflow. This covers 31,743 possible inputs to the one-variable function, not raw datasets. Both checks rely on Arb. The [double-rounding test](reference/test_table16.py) compares every entry with the separately rounded binary32 result narrowed to half. Exactly three input words differ: 3584, 11580 and 29678. For gap 0x0e00 the direct result is 1365. The binary32 result is 1365.5, which rounds to 1366 on conversion to half.

Validation on this build covered 117 native-versus-Arb fits across the nine pairs, including adjacent values, subnormals and overflow. The two smallest positive binary64 observations with binary64 Beta output needed 2304 MPFR bits and 2048 Arb bits. Both returned positive infinity for the second shape. No fixture required the maximum precision budgets.
