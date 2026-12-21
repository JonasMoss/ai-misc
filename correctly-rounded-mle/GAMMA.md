# Gamma

Positive observations, zero location, shape a, rate a/m and scale m/a, where m is the exact sample mean. The [claims register](CLAIMS.md) lists what is claimed here: M1, M2, M8 and M9 for the mathematics, R1 and R4 for references and N1 for the native fit. The search and precision budgets shared with Beta are in [FORMATS.md](FORMATS.md). [ROUNDING.md](ROUNDING.md) covers exact ties. The shape function of a supplied gap is a separate track in [SHAPE.md](SHAPE.md).

## Model

Write m for the sample mean and d = log(m) - mean(log x). By strict Jensen, d > 0 unless the sample is constant. With shape a and rate b, the log likelihood per observation is, up to an additive constant,

    a log b - log Γ(a) + (a-1) mean(log x) - b m.

For each a > 0 its unique maximum over b is b = a/m. Substitution gives the profile derivative G(a) - d, where G(a) = log a - ψ(a) and ψ is digamma. G is strictly decreasing, since ψ'(a) = sum over j ≥ 0 of 1/(a+j)² exceeds the integral 1/a. By the [Binet bounds](SHAPE.md#reciprocal-tails), 1/(2a) < G(a) < 1/a, so G runs from +∞ to 0. Hence for d > 0 the profile has exactly one stationary point, a maximum, and the MLE exists and is unique. For a constant sample d = 0, and Stirling's formula gives a profile log likelihood growing as (log a)/2 plus a bounded term, so no finite MLE exists.

## Sign tests

Write a for the exact solution of G(a)=d. At a positive rounding boundary b the following expressions are positive exactly when the target exceeds b.

| Target | Sign test |
| --- | --- |
| Shape a | G(b) - d |
| Rate a/m | G(b m) - d |
| Scale m/a | d - G(m/b) |

These tests follow from strict decrease of G.

The model, the MLE's existence and uniqueness, the constant case and these sign tests are proved in Lean ([M1, M2](CLAIMS.md#mathematics)), with ψ defined as the derivative of log Γ. The Lean proof of strict decrease avoids the series for ψ′: log-convexity of Γ gives log(a-1) ≤ ψ(a) ≤ log a, so G(a+n) tends to 0, and the recurrence ψ(a+1) = ψ(a) + 1/a then writes G(a) as the sum over m ≥ 0 of 1/(a+m) - log(1 + 1/(a+m)), each term strictly decreasing. The proof of no MLE for a constant sample uses G > 0 instead of Stirling's formula. The bounds 1/(2a) < G(a) < 1/a are not needed there.

## Interval reference from observations

    python verify/reference/gamma_fit.py 0x3f800000 0x40800000
    python verify/reference/test_fit.py

The example is the sample [1, 4]. The CLI accepts hexadecimal binary32 encodings to avoid an implicit decimal conversion. Each row gives the name, exact output bits, decimal display and largest working precision requested for that search. Mean comparisons use exact fractions.

The Python function from_sample(words) in [gamma_fit](verify/reference/gamma_fit.py) returns a dictionary mapping names to (binary32 bits, working precision). It treats observations as exact positive finite binary32 values. It also reports rounded mean and gap, for display only. Empty and constant samples are rejected. A constant sample has no finite MLE.

Let m be the exact arithmetic mean, and d = log(m) - mean(log x). The usual sufficient statistics at fixed n are sum(x) and sum(log x). We keep an exact rational sum of the dyadic observations. For each distinct x use the exact ratio r=x/m and t=r-1. Since mean(t)=0,

    d = mean(t - log(1+t)).

Each contribution is nonnegative. For r near one, Arb evaluates log1p(t). For small r we evaluate log(r) directly to avoid losing r in 1+t. Interval precision increases on inconclusive signs. Repeated values are grouped and each precision's gap is cached. This reference uses memory proportional to the number of distinct observations.

Midpoints and threshold products or quotients are formed as exact fractions before conversion to Arb. Binary search includes the zero/subnormal and finite/overflow boundaries. Exact mean ties use even parity. Unresolved interval comparisons raise ArithmeticError at the 2048-bit limit, including possible exact ties. The input space has not been exhaustively tested. 

For [1,4], rate and scale round to 0x3f7529a4 and 0x3f85a880. Computing them from binary32 shape instead gives 0x3f7529a5 and 0x3f85a87f. For [1,2], rounding d to binary32 and applying the [shape function](SHAPE.md) gives 0x410a74b4 instead of 0x410a74b3. The tests cross-check with the identity d = log(m^n/product(x))/n and 640-bit Arb evaluations.

## Native raw-data fit

[cr_gamma.h](include/cr_gamma.h) takes n packed IEEE words of 16, 32 or 64 bits as exact positive observations and returns shape a, rate a/m and scale m/a, each rounded separately to 16, 32 or 64 bits.

    #include "cr_gamma.h"
    const float x[] = {1.0f, 4.0f};
    cr_result r;
    int status = cr_gamma_fit(x, 2, 32, 32, &r);
    if (status == CR_OK) {
        /* r.bits[0..2]: shape, rate, scale encodings, all faithful.
           r.nearest == 7: all three certified nearest-even.
           r.nearest & CR_RATE: just the rate. */
    }

A clear bit says only that nearest rounding was not established; the value is then one of the two encodings enclosing the estimate, counting zero and +infinity. CR_INVALID covers null pointers, an empty sample, a width other than 16, 32 or 64, and an observation that is not positive and finite. CR_CONSTANT means all observations are equal: no finite MLE. CR_UNRESOLVED is a defensive exit that a correct build never takes. Only CR_OK writes the result. The caller must keep the input unchanged during the call.

From Python, after `./build.ps1`:

    python verify/tests/cr.py gamma 32 32 1 4

Three routes decide, in order. Each certifies or hands over; none narrows what the next one checks.

1. **Binary64 filter**, when input and output both have at most 32 bits. Binary16 data are exactly binary32 values, so one filter serves both. [Budget below](#binary64-first-pass).
2. **MPFR search** at 160, 384, 1024, 2304, 4608 and 8192 bits, each pass from the raw data. On the 160-bit pass with binary64 output and 16- or 32-bit input, a double-double [prediction](FORMATS.md#binary64-output-prediction) is checked first.
3. **Faithful fallback** on the 8192-bit pass only, [argued below](#why-the-mpfr-fallback-stops).

The precision field reports 53 for the filter, otherwise the deciding pass. [cr_gamma_avx2.dll](#avx2) exports the same function.

### Why the MPFR fallback stops

This is a hand argument under the [common assumptions](CLAIMS.md#kinds-of-evidence), with correctly directed [MPFR](https://www.mpfr.org/mpfr-current/mpfr.html) operations. It concerns numerical decisions, not resource failures or bugs in dependencies.

1. The exact sum of positive binary64 values is a multiple of 2^-1074 below 2^1088, so the 2162-bit accumulator is exact for every partial sum, whatever the grouping. Equal observations are [grouped](FORMATS.md#grouping): a count times a value needs at most 64 + 53 bits, below every pass precision, so it is exact. A downward MPFR log and, if inexact, its successor bound the true log; counts multiply these bounds with directed rounding. The directed sums give lower and upper bounds for d = log(m) - mean(log x), and d > 0 for a nonconstant sample.
2. The three sign comparisons are derived [above](#sign-tests). For each exact test boundary b, use q = b, b m or m/b. To bound G(q) = log(q) - digamma(q) from below, evaluate at an upper bound on q, rounding log down and digamma up; reverse for the upper bound. Every midpoint of every output format, including the overflow threshold, is exact in MPFR ([FORMATS](FORMATS.md#exact-boundaries)).
3. Binary search takes at most 64 comparisons per estimate per pass. An undecided midpoint sends the whole fit to the next pass. On the 8192-bit pass the two neighbouring encodings are tested instead; strict signs there prove either is faithful, and the even one is returned without claiming a tie. At zero and infinity, positivity and finiteness of the estimate give the outer signs.
4. It remains to show that on the 8192-bit pass the neighbour tests are strict whenever the midpoint test is not. Every argument q lies between 2^-2149 and 2^2099. A finite encoding and the adjacent midpoint differ by at least 2^-55 times the larger, a relative separation that positive scaling and inversion preserve. Since 1/(2q²) ≤ -G'(q) ≤ 1/q², by the trigamma series and the trapezoidal bound, the residuals at the two points differ by at least 2^-2155. Steps 4 and 6 are proved in Lean ([Fallback.lean](verify/lean/CrMle/Fallback.lean)): `G_half_lip` is the integrated lower bound, `gap_lo` and `gap_hi` the format spacing (2^-(p+1) relative, for any format), `sep_mul` and `sep_div` the residual gaps for q = cz and q = c/z, `binary64_sep` the number 2^-2155 and `decisive` the conclusion of step 6.
5. At 8192 bits each rounding has relative error at most 2^-8191. The product of the sum and a boundary needs at most 2216 bits and is exact; one division perturbs q by a relative 2^-8191, which moves G by at most 2^-8190/q. Fewer than 2^64 log terms of magnitude below 745, the mean, its log and the digamma, all below 2^2152 in magnitude, leave an absolute error below 2^-5900 in either residual bound.
6. So if the midpoint test is undecided, its enclosure of width below 2^-5899 contains zero, and the midpoint residual is within 2^-5899 of zero. By monotonicity the residuals at the two neighbours lie on opposite sides at distance at least 2^-2155 - 2^-5899, far beyond their error: both tests are strict.

This proves the faithful fallback without deciding whether exact halfway cases exist; [ROUNDING.md](ROUNDING.md) treats those. The error bound of step 5 is conservative and not machine-checked; the separation is. The previous binary32-only library used the same argument with smaller numbers at 768 bits.

### Binary64 first pass

The following manual error budget uses the [common assumptions](CLAIMS.md#kinds-of-evidence) and u = 2^-53. It covers binary16 and binary32 data, since every binary16 value is a binary32 value, read exactly into binary64. The filter emits a result only when both rounding boundaries of each of the three estimates, in the output format, pass strict tests. Newton iteration merely proposes candidates. Zero, infinity, boundaries outside the filter range, and inconclusive tests go to MPFR. The reference build skips this filter.

* Pairwise reduction with leaves of at most 32 values puts at most 96 additions on a path. With integer conversion and division, the relative error in the positive mean m is below 101u. The relative factors are bounded by (1+u)^98 and (1-u)^98. The computed mean is called c below.
* The log routine uses exact exponent extraction, degree 23 atanh expansion and |z| ≤ 1/5. The [shape-function budget](SHAPE.md#error-budget-of-the-filter) applies with exponents extended to [-150,129]. The series contributes less than 60u absolute error. The rounded log 2, multiplication and final addition add less than 330u. Allow 512u per log. Since absolute logs are below 105, even with cancellation the reduction contributes less than 11000u absolute error in the average. Including log(c), its argument error and final subtraction, 2^-37 covers the total gap error.
* For a tight cluster use t=(x-c)/c. Exactly, d = mean(H(t)) - H((m-c)/c), H(t)=t-log(1+t). The omitted correction is below 2^-90 because |(m-c)/c| < 103u. Accepted t values have magnitude below 0.126. Subtraction is exact by Sterbenz and division introduces at most u relative error. After factoring t², the Taylor polynomial starts at 1/2. The remaining absolute coefficient sum evaluated at |t| is below 0.05, and truncation after degree 20 costs at most 0.126^19/(21*(1-0.126)). The exact factored function exceeds 0.44. Fewer than 64 rounding factors per expanded term (including the rounded t) plus 98 reduction factors give under 300u relative error in the positive average. Thus 2^-90 + 2^-40 times the computed gap covers the error. A zero term is exact.
* For a midpoint b, using c instead of m changes the computed threshold x by less than 110u relative to the exact threshold. Since |G'(q)| ≤ 1/q² this costs less than 120u/x. The [shape-function budget](SHAPE.md#error-budget-of-the-filter) uses 2^-42 times (d+1/x+indicator(x<16)) for evaluation alone. The large-x formula remains valid up to 2^200 as the reciprocal and squared reciprocal are normal and the polynomial is evaluated by Horner's rule. Allow 2^-40 times that same sum in addition to the gap budget, including slack for rounding the bound. Strict signs then bracket the exact target within the proposed rounding cell. Binary16 and binary32 midpoints are exact in binary64.
* On failure the MPFR search recomputes everything from the raw sample. It never uses the fast statistics as exact values. The nearest bits mean the same on every route.

These are analytic bounds and differential tests, not a mechanically verified proof of the C code.

### AVX2

build/cr_gamma_avx2.dll exports the same function; only binary32 input takes the vector reduction. Native callers must check for OS-enabled AVX2 before loading it; [cr.py](verify/tests/cr.py) does so on Windows.

The [vector log](src/common/avx2_log.h) converts four binary32 values exactly to four binary64 lanes. Each lane follows the same ln_pos polynomial and exponent reduction as the scalar implementation, using explicit multiply/add without contraction. The biased exponent plus the high mantissa bit is an integer small enough to encode exactly in the low bits of 2^52. Subtracting 2^52+1023 recovers the signed exponent exactly. Conversion precedes bit extraction so even binary32 subnormals become normal binary64 inputs.

A leaf of up to 96 observations has at most 24 lane additions, two horizontal levels and three scalar leftovers. Recursive splits round the left child size down to a multiple of 16. The larger child is at most n/2+16, so after 58 levels even size_t maximum is below 97. This stays within the scalar budget of 96 addition steps per path. The clustered recalculation, sign checks, directed MPFR escalation and faithful fallback are unchanged. The changed sum order can affect which route decides.

## Validation record

[CLAIMS.md](CLAIMS.md#differential-tests) lists the differential tests and their results. Local tag gamma-v0.1.0 records the state before the three-library split.
