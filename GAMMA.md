# Gamma

Positive observations, zero location, shape a, rate a/m and scale m/a, where m is the exact sample mean. The [claims register](CLAIMS.md) lists what is claimed here: M1, M2, M8 and M9 for the mathematics, R1 and R4 for references and N1 for the native fit. [ROUNDING.md](ROUNDING.md) covers exact ties. The shape function of a supplied gap is a separate track in [SHAPE.md](SHAPE.md).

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

## Interval reference from observations

    python reference/gamma_fit.py 0x3f800000 0x40800000
    python reference/test_fit.py

The example is the sample [1, 4]. The CLI accepts hexadecimal binary32 encodings to avoid an implicit decimal conversion. Each row gives the name, exact output bits, decimal display and largest working precision requested for that search. Mean comparisons use exact fractions.

The Python function from_sample(words) in [gamma_fit](reference/gamma_fit.py) returns a dictionary mapping names to (binary32 bits, working precision). It treats observations as exact positive finite binary32 values. It also reports rounded mean and gap, for display only. Empty and constant samples are rejected. A constant sample has no finite MLE.

Let m be the exact arithmetic mean, and d = log(m) - mean(log x). The usual sufficient statistics at fixed n are sum(x) and sum(log x). We keep an exact rational sum of the dyadic observations. For each distinct x use the exact ratio r=x/m and t=r-1. Since mean(t)=0,

    d = mean(t - log(1+t)).

Each contribution is nonnegative. For r near one, Arb evaluates log1p(t). For small r we evaluate log(r) directly to avoid losing r in 1+t. Interval precision increases on inconclusive signs. Repeated values are grouped and each precision's gap is cached. This reference uses memory proportional to the number of distinct observations.

Midpoints and threshold products or quotients are formed as exact fractions before conversion to Arb. Binary search includes the zero/subnormal and finite/overflow boundaries. Exact mean ties use even parity. Unresolved interval comparisons raise ArithmeticError at the 2048-bit limit, including possible exact ties. The input space has not been exhaustively tested. 

For [1,4], rate and scale round to 0x3f7529a4 and 0x3f85a880. Computing them from binary32 shape instead gives 0x3f7529a5 and 0x3f85a87f. For [1,2], rounding d to binary32 and applying the [shape function](SHAPE.md) gives 0x410a74b4 instead of 0x410a74b3. The tests cross-check with the identity d = log(m^n/product(x))/n and 640-bit Arb evaluations.

## Native raw-data fit

The function in [cr_gamma_fit.h](include/cr_gamma_fit.h) takes the supplied binary32 values as exact observations. The distribution has zero location. Shape a, rate a/m and scale m/a are three separately rounded outputs, where m is the exact sample mean.

    float x[] = {1.0f, 4.0f};
    cr_gamma_result r;
    int status = cr_gamma_fit_f32(x, 2, &r);
    if (status == CR_OK) {
        /* r.shape, r.rate and r.scale are faithful.
           r.nearest == 7 means all three are certified nearest-even.
           Test r.nearest & CR_RATE for just the rate. */
    }

The bit mask uses 1 for shape, 2 for rate, 4 for scale. A clear bit says only that nearest rounding was not established. Faithful means either enclosing binary32 value, or the value itself if representable. Include +0 and +infinity as endpoints for underflow and overflow. Invalid inputs, empty arrays, null pointers and constant samples have no result. A defensive CR_INTERNAL check refuses to emit an unverified result if the enclosure invariants fail.

The wrapper first converts Python numbers to float32. Pass exact binary32 values to avoid ambiguity in decimal parsing. The native library uses GMP and MPFR. The original shape-only DLL is independent. The separate forced.dll deliberately suppresses some successful midpoint tests and is for tests only.

Only the Windows build was tested. The binary64 filter below runs before the directed MPFR fallback. The caller must keep the input stable throughout the call. No input-sized scratch space is required. See [benchmarks](BENCH.md).

### Why the MPFR fallback stops

This is a hand argument under the [common assumptions](CLAIMS.md#kinds-of-evidence), with correctly directed [MPFR](https://www.mpfr.org/mpfr-current/mpfr.html) operations. The proof concerns numerical decisions, not runtime resource failures or bugs in dependencies.

1. The positive sample sum is a multiple of 2^-149 below 2^192. Its scaled integer fits 341 bits, so 384 bits suffice even for every partial sum. The count is exact. Groups of identical values are counted in 64 direct-mapped bins. A collision flushes the previous group. Each count times its binary32 value is exact (at most 88 significant bits). A downward MPFR log and, if inexact, its immediate successor bound the true log. Group weights multiply these bounds with directed rounding. The directed log sums yield lower and upper bounds for d = log(m) - mean(log x). A nonconstant sample has d > 0.
2. The three sign comparisons are derived [above](#sign-tests). For each exact test boundary b, use q=b, b m or m/b. To bound G(q)=log(q)-digamma(q) from below evaluate at an upper bound on q, rounding log down and digamma up. Reverse for the upper bound. All binary32 midpoints, including the overflow threshold, are exact in binary64.
3. Binary search takes at most 31 comparisons per parameter per pass. At 128 bits any ambiguity triggers a new pass at 768 bits. If a midpoint is still unresolved, check the two neighboring values. Strict bracketing proves either is faithful. Choose the even one, without claiming a tie. At zero and infinity positivity and finiteness of the real estimate give the outside signs for free.
4. Here is a conservative separation argument for that last check. A finite positive threshold or midpoint lies in [2^-150,2^128], so 2^-299 ≤ q ≤ 2^278. At 768 bits each nonzero elementary rounding has relative error at most u=2^-767. Each log term has magnitude below 128. Even after fewer than 2^64 grouped additions, the absolute error of a directed average is below 2^75 u by the product bound (1+u)^(n+3)-1 ≤ 2(n+2)u applied to each summand before averaging. Mean division and log plus the final subtraction leave gap error below 2^80 u.
5. The products b times sum or count are exact at 768 bits. The single threshold division gives relative error at most u. For positive q the trigamma series and the trapezoidal bound for the convex function (q+t)^-2 give 1/(2q²) ≤ -G'(q) ≤ 1/q². Thus threshold perturbation changes G by at most 2u/q. Since 0 < G(q) < 1/q and |log q| < 210, the magnitudes of the log, digamma, differences and all rounded approximations are below 2^302. Adding all rounding errors gives absolute error below 2^310 u < 2^-450 for either residual bound.
6. A nonzero finite endpoint and the midpoint have separation at least 2^-26 times the larger of the two. This relative separation is unchanged by positive scaling or inversion. Integrating the derivative bound gives a residual separation of at least 2^-27 / max(q1,q2) ≥ 2^-305. Therefore if the midpoint interval contains zero, the two finite endpoint signs are separated from zero by far more than the error bound. They must resolve in opposite directions. The same argument applies to the one finite positive neighbor at either extreme.

This proves the intended faithful fallback without deciding whether exact halfway cases exist. The implementation and bounds are not mechanically verified. The 768-bit choice is deliberately conservative.

### Binary64 first pass

The following manual error budget uses the [common assumptions](CLAIMS.md#kinds-of-evidence) and u = 2^-53. The optimization only emits a result when both rounding boundaries for each of the three parameters pass strict tests. Newton iteration merely proposes candidates. Zero, infinity, thresholds outside the filter range, and inconclusive tests go to MPFR. The compiled mpfr_only variant bypasses this filter.

* Pairwise reduction with leaves of at most 32 values puts at most 96 additions on a path. With integer conversion and division, the relative error in the positive mean m is below 101u. The relative factors are bounded by (1+u)^98 and (1-u)^98. The computed mean is called c below.
* The log routine uses exact exponent extraction, degree 23 atanh expansion and |z| ≤ 1/5. The [shape-function budget](SHAPE.md#error-budget-of-the-filter) applies with exponents extended to [-150,129]. The series contributes less than 60u absolute error. The rounded log 2, multiplication and final addition add less than 330u. Allow 512u per log. Since absolute logs are below 105, even with cancellation the reduction contributes less than 11000u absolute error in the average. Including log(c), its argument error and final subtraction, 2^-37 covers the total gap error.
* For a tight cluster use t=(x-c)/c. Exactly, d = mean(H(t)) - H((m-c)/c), H(t)=t-log(1+t). The omitted correction is below 2^-90 because |(m-c)/c| < 103u. Accepted t values have magnitude below 0.126. Subtraction is exact by Sterbenz and division introduces at most u relative error. After factoring t², the Taylor polynomial starts at 1/2. The remaining absolute coefficient sum evaluated at |t| is below 0.05, and truncation after degree 20 costs at most 0.126^19/(21*(1-0.126)). The exact factored function exceeds 0.44. Fewer than 64 rounding factors per expanded term (including the rounded t) plus 98 reduction factors give under 300u relative error in the positive average. Thus 2^-90 + 2^-40 times the computed gap covers the error. A zero term is exact.
* For a midpoint b, using c instead of m changes the computed threshold x by less than 110u relative to the exact threshold. Since |G'(q)| ≤ 1/q² this costs less than 120u/x. The [shape-function budget](SHAPE.md#error-budget-of-the-filter) uses 2^-42 times (d+1/x+indicator(x<16)) for evaluation alone. The large-x formula remains valid up to 2^200 as the reciprocal and squared reciprocal are normal and the polynomial is evaluated by Horner's rule. Allow 2^-40 times that same sum in addition to the gap budget, including slack for rounding the bound. Strict signs then bracket the exact target within the proposed rounding cell.
* On failure the MPFR path recomputes everything from the raw sample. It never uses the fast statistics as exact values. The returned nearest bits have the same meaning for both paths.

These are analytic bounds and differential tests, not a mechanically verified proof of the C code.

### AVX2

On this Windows x64 machine, python tools/fit.py --simd 1 2 3 4 selects build/fit_avx2.dll. Python callers can use fit(xs, simd=True). The scalar implementation remains the default. The Windows wrapper checks for OS-enabled AVX2. Native callers must check support before using the separate DLL. The exported function and result mask are identical.

[AVX2 implementation](src/avx2_fit.h) converts four binary32 values exactly to four binary64 lanes. Each lane follows the same ln_pos polynomial and exponent reduction as the scalar implementation, using explicit multiply/add without contraction. The biased exponent plus the high mantissa bit is an integer small enough to encode exactly in the low bits of 2^52. Subtracting 2^52+1023 recovers the signed exponent exactly. Conversion precedes bit extraction so even binary32 subnormals become normal binary64 inputs.

A leaf of up to 96 observations has at most 24 lane additions, two horizontal levels and three scalar leftovers. Recursive splits round the left child size down to a multiple of 16. The larger child is at most n/2+16, so after 58 levels even size_t maximum is below 97. This stays within the scalar budget of 96 addition steps per path. The clustered recalculation, sign checks, directed MPFR escalation and faithful fallback are unchanged. The changed sum order can affect which path is taken.

## Validation record

The milestone rerun checked all 13,937 archived ranges, 11,331 sampled reference decisions, 30,132 C shape comparisons, 108 raw reference fits, 159 C fits, nine forced-fallback cases, and 1,001 scalar plus 1,001 AVX2 comparisons with the MPFR-only path. Alignment and invalid-input tests passed. This rerun audited archived counts rather than repeating the full sweep. Local tag gamma-v0.1.0 records this state. See [CLAIMS.md](CLAIMS.md#differential-tests) for the other differential tests.
