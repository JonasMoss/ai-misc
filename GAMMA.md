# Gamma

Positive observations, zero location, shape a, rate a/m and scale m/a, where m is the exact sample mean. The [claims register](CLAIMS.md) lists what is claimed here: M1, M2, M8 and M9 for the mathematics, S1 to S4 for supplied statistics, R1 and R4 for references and N1 for the native fit. [ROUNDING.md](ROUNDING.md) covers exact ties.

## Model

Write m for the sample mean and d = log(m) - mean(log x). By strict Jensen, d > 0 unless the sample is constant. With shape a and rate b, the log likelihood per observation is, up to an additive constant,

    a log b - log Γ(a) + (a-1) mean(log x) - b m.

For each a > 0 its unique maximum over b is b = a/m. Substitution gives the profile derivative G(a) - d, where G(a) = log a - ψ(a) and ψ is digamma. G is strictly decreasing, since ψ'(a) = sum over j ≥ 0 of 1/(a+j)² exceeds the integral 1/a. By the [Binet bounds](#reciprocal-tails), 1/(2a) < G(a) < 1/a, so G runs from +∞ to 0. Hence for d > 0 the profile has exactly one stationary point, a maximum, and the MLE exists and is unique. For a constant sample d = 0, and Stirling's formula gives a profile log likelihood growing as (log a)/2 plus a bounded term, so no finite MLE exists.

## Sign tests

Write a for the exact solution of G(a)=d. At a positive rounding boundary b the following expressions are positive exactly when the target exceeds b.

| Target | Sign test |
| --- | --- |
| Shape a | G(b) - d |
| Rate a/m | G(b m) - d |
| Scale m/a | d - G(m/b) |

These tests follow from strict decrease of G.

## Supplied binary32 gap

For an exact positive finite binary32 statistic d we solve log(a) - digamma(a) = d and round a to binary32. Computing d from observations is a separate problem, treated in the sections after this one.

### Reference

[gamma32.py](reference/gamma32.py) rounds the unique positive solution of G(x) = d to nearest binary32, ties to even, for exact positive finite binary32 d. No rate, NaN, signed zero or negative input handling. Output may overflow to positive infinity.

A binary64 approximation guesses a bin. The two boundaries are exact binary64 midpoints, using 2^128 as the successor at overflow. FLINT Arb evaluates G at these points with increasing precision. Strict opposite signs certify the bin. A wrong guess leads to a bracketed binary search. If even 1280 bits cannot resolve a sign, raise an error, never assume a tie. There is no all-input termination proof. See https://flintlib.org/doc/arb.html and https://dlmf.nist.gov/5.9 .

### Reciprocal tails

Binet's integral gives 1/(2x) < G(x) < 1/(2x)+1/(12x²).
Also G(x)<1/x by the recurrence and ψ(x+1)>log x (integrate log against the Gamma(x+1,1) density and use strict Jensen on the reciprocal). Therefore the solution is strictly between 1/(2d) and 1/d.

* For d ≤ 2^-51 put r=1/(2d). Substituting r+1 in the upper bound gives G(r+1)<d. Thus x-r<1 and (x-r)/r<2^-50.
* For d ≥ 2^58 put r=1/d. By recurrence G(x)=1/x+log x-ψ(1+x), and ψ(1+x)<ψ(2)<1. Since x>1/(2d), (r-x)/r < (log(2d)+1)/d < 2^-50 (the bound decreases with d).

Neither interval can include any rounding boundary. Write r=2^k/M with positive integer M<2^24. Every positive binary32 midpoint including the overflow threshold is B=N·2^j with odd 1<N<2^25. The first midpoint at zero is far below r (r>2^-128). If j>k then B≥3·2^(k+1)>2r. Otherwise B-r=2^j(NM-2^(k-j))/M, and NM is not a power of two because N>1 is odd, so |B-r|≥2^j/M. Hence |B-r|/r≥2^(j-k)=B/(NMr)≥1/(2NM)>2^-50 whenever B≥r/2, since NM<2^49. Boundaries with B<r/2 are farther than r/2. So every boundary is more than 2^-50 r from r, while the solution is closer. The code rounds r using integer division and remainder.

The argument covers 1,224,736,768 inputs analytically. The remaining 914,358,271 were scanned (see the [scan](#scan)). This is a numerical reference relying on Arb and the implementation, not a Lean proof. Tests recheck sampled outputs using the same Arb library at 320 bits.

### Scan

| Method | Inputs |
| --- | ---: |
| Reciprocal shortcut, analytical argument | 1,224,736,768 |
| Arb midpoint checks resolved at 80 bits | 882,570,206 |
| Arb midpoint checks resolved after increasing to 128 bits | 31,788,065 |
| Total | 2,139,095,039 |

The [tail proof](#reciprocal-tails) and the scan together cover the positive finite domain. The scan had no unresolved inputs. These precision counts describe this algorithm, not a lower bound on precision or a proof about a future C implementation. The archive contains chunk summaries only. It cannot identify the closest rounding midpoint or reconstruct every output.

[Chunk summaries](results/chunks.jsonl) combine 13,936 checkpoint records. The [initial range](reference/scan-3f800000-3f900000.jsonl) is separate. [Final status](results/status.json) is a snapshot.

To rerun the parallel scan on Windows, use python reference/scan_all.py. It reuses the initial range and resumes local checkpoints. It starts with four idle-priority workers on a fresh checkout. Edit reference/workers.txt to select 0 (pause) through 8 workers. To independently recompute the initial range run scan.py from an empty working directory with arguments 0x3f800000 0x3f900000.

### C routine

[cr_gamma_shape_f32](src/gamma.c) takes a positive finite binary32 statistic and returns a binary32 shape. Input 1 gives bits 0x3f1d9521. The compiled Windows DLL passed a complete input sweep using midpoint filtering and Arb escalation. The error analysis below is manual. Correct rounding on other builds requires retesting.

The initial reciprocal shape is w=d(1+1/(1+d)). Five approximate Newton steps solve G(1/w)=d using a Bernoulli expansion, recurrence and a reduced logarithm series. The reciprocal tails follow the [tail proof](#reciprocal-tails). The [first sweep](results/gamma32-before.json) found five one-step errors, now corrected by input bits and covered by tests. Mismatch rows are input, observed output and reference output bits. The initial harness compiled the candidate inline and used a different screening threshold.

The second sweep called the exported function on 2,139,095,039 inputs. It escalated 15,003 decisions to the reference, with zero mismatches. The 32 closest recorded residuals are tuples of relative absolute score residual, input bits, answer bits and lower neighbor bits of the tested boundary. Residual is not a distance in output ULPs.

Timings are in [BENCH.md](BENCH.md#gamma-shape-function).

### Error budget of the filter

The harness tests both adjacent rounding boundaries of the proposed output. For the reciprocal tails, multiplying a binary32 input by a midpoint takes at most 49 significant bits and is exact in binary64. Overflow uses the midpoint between the largest finite float and 2^128. Elsewhere the harness tests the sign of G(x)-d at each midpoint x. The following conservative error budget explains the filter and is not machine checked.

- For y ≥ 16 the Bernoulli series through y^-12 has truncation error below y^-14/12 by the [Binet argument](lean/gamma/README.md). This is less than 2^-55/y. The Horner evaluation is dominated by 1/(2y). With unit roundoff u=2^-53, expanding the polynomial gives fewer than 64 rounding factors along each term including repeated powers of the reciprocal. The sum of absolute terms is below 1/y. Allow 80u/y including truncation.
- For x < 16 shift to y=x+16. The input x is an exact midpoint. The shift and denominators x+j may round. The 16 positive reciprocals sum to at most 1/x+4. Allow 24u times this bound for denominator rounding, division and summation. Rounding y changes exact G(y) by less than 2u/y since the trigamma series gives 0 < -G'(y) ≤ 1/y².
- The logarithm reduction is exact apart from arithmetic after extracting the exponent. The reduced argument is in [0.75,1.5), so |z| ≤ 1/5. The omitted tail after degree 23 is below 2(1/5)^25/(25(1-1/25)). Subtraction from 1 is exact. Each term of the expanded Horner evaluation has fewer than 128 rounding factors including the division forming z and rounded coefficients. The absolute series sums to less than 0.41. For exponents of magnitude at most 61, including multiplication by rounded log 2 and final addition, allow 256u absolute error per log.
- Combining the terms and final additions fits inside the screening allowance 2048u times (d + 1/x + indicator(x<16)). This includes slack for rounding the allowance itself. If either sign is too close to call, use Arb. The C filter shares logarithm code with the solver. The result is conditional on this error budget and the floating-point environment, not an independent Arb evaluation of every input.

The sweep assumes IEEE round-to-nearest, ties to even, gradual underflow, binary64 intermediate operations and no floating-point contraction or fast math. No promises for invalid inputs, exception flags or other rounding modes.

## Interval reference from observations

    python reference/gamma_fit.py 0x3f800000 0x40800000
    python reference/test_fit.py

The example is the sample [1, 4]. The CLI accepts hexadecimal binary32 encodings to avoid an implicit decimal conversion. Each row gives the name, exact output bits, decimal display and largest working precision requested for that search. Mean comparisons use exact fractions.

The Python module [gamma_fit](reference/gamma_fit.py) provides two distinct contracts. Both return dictionaries mapping names to (binary32 bits, working precision).

* from_summary(mean_bits, gap_bits) treats both positive finite statistics as exact and returns shape, rate and scale.
* from_sample(words) treats observations as exact positive finite binary32 values. It also reports rounded mean and gap, for display only. Empty and constant samples are rejected. A constant sample has no finite MLE.

Let m be the exact arithmetic mean, and d = log(m) - mean(log x). The usual sufficient statistics at fixed n are sum(x) and sum(log x). We keep an exact rational sum of the dyadic observations. For each distinct x use the exact ratio r=x/m and t=r-1. Since mean(t)=0,

    d = mean(t - log(1+t)).

Each contribution is nonnegative. For r near one, Arb evaluates log1p(t). For small r we evaluate log(r) directly to avoid losing r in 1+t. Interval precision increases on inconclusive signs. Repeated values are grouped and each precision's gap is cached. This reference uses memory proportional to the number of distinct observations.

Midpoints and threshold products or quotients are formed as exact fractions before conversion to Arb. Binary search includes the zero/subnormal and finite/overflow boundaries. Exact mean ties use even parity. Unresolved interval comparisons raise ArithmeticError at the 2048-bit limit, including possible exact ties. The input space has not been exhaustively tested. This is an interval reference, separate from the C shape-only routine.

For [1,4], rate and scale round to 0x3f7529a4 and 0x3f85a880. Computing them from binary32 shape instead gives 0x3f7529a5 and 0x3f85a87f. For [1,2], rounding d before inversion changes shape from 0x410a74b3 to 0x410a74b4. The tests cross-check with the identity d = log(m^n/product(x))/n and 640-bit Arb evaluations.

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
* The log routine uses exact exponent extraction, degree 23 atanh expansion and |z| ≤ 1/5. The [shape-function budget](#error-budget-of-the-filter) applies with exponents extended to [-150,129]. The series contributes less than 60u absolute error. The rounded log 2, multiplication and final addition add less than 330u. Allow 512u per log. Since absolute logs are below 105, even with cancellation the reduction contributes less than 11000u absolute error in the average. Including log(c), its argument error and final subtraction, 2^-37 covers the total gap error.
* For a tight cluster use t=(x-c)/c. Exactly, d = mean(H(t)) - H((m-c)/c), H(t)=t-log(1+t). The omitted correction is below 2^-90 because |(m-c)/c| < 103u. Accepted t values have magnitude below 0.126. Subtraction is exact by Sterbenz and division introduces at most u relative error. After factoring t², the Taylor polynomial starts at 1/2. The remaining absolute coefficient sum evaluated at |t| is below 0.05, and truncation after degree 20 costs at most 0.126^19/(21*(1-0.126)). The exact factored function exceeds 0.44. Fewer than 64 rounding factors per expanded term (including the rounded t) plus 98 reduction factors give under 300u relative error in the positive average. Thus 2^-90 + 2^-40 times the computed gap covers the error. A zero term is exact.
* For a midpoint b, using c instead of m changes the computed threshold x by less than 110u relative to the exact threshold. Since |G'(q)| ≤ 1/q² this costs less than 120u/x. The [shape-function budget](#error-budget-of-the-filter) uses 2^-42 times (d+1/x+indicator(x<16)) for evaluation alone. The large-x formula remains valid up to 2^200 as the reciprocal and squared reciprocal are normal and the polynomial is evaluated by Horner's rule. Allow 2^-40 times that same sum in addition to the gap budget, including slack for rounding the bound. Strict signs then bracket the exact target within the proposed rounding cell.
* On failure the MPFR path recomputes everything from the raw sample. It never uses the fast statistics as exact values. The returned nearest bits have the same meaning for both paths.

These are analytic bounds and differential tests, not a mechanically verified proof of the C code.

### AVX2

On this Windows x64 machine, python tools/fit.py --simd 1 2 3 4 selects build/fit_avx2.dll. Python callers can use fit(xs, simd=True). The scalar implementation remains the default. The Windows wrapper checks for OS-enabled AVX2. Native callers must check support before using the separate DLL. The exported function and result mask are identical.

[AVX2 implementation](src/avx2_fit.h) converts four binary32 values exactly to four binary64 lanes. Each lane follows the same ln_pos polynomial and exponent reduction as the scalar implementation, using explicit multiply/add without contraction. The biased exponent plus the high mantissa bit is an integer small enough to encode exactly in the low bits of 2^52. Subtracting 2^52+1023 recovers the signed exponent exactly. Conversion precedes bit extraction so even binary32 subnormals become normal binary64 inputs.

A leaf of up to 96 observations has at most 24 lane additions, two horizontal levels and three scalar leftovers. Recursive splits round the left child size down to a multiple of 16. The larger child is at most n/2+16, so after 58 levels even size_t maximum is below 97. This stays within the scalar budget of 96 addition steps per path. The clustered recalculation, sign checks, directed MPFR escalation and faithful fallback are unchanged. The changed sum order can affect which path is taken.

## Validation record

The milestone rerun checked all 13,937 archived ranges, 11,331 sampled reference decisions, 30,132 C shape comparisons, 108 raw reference fits, 159 C fits, nine forced-fallback cases, and 1,001 scalar plus 1,001 AVX2 comparisons with the MPFR-only path. Alignment and invalid-input tests passed. This rerun audited archived counts rather than repeating the full sweep. Local tag gamma-v0.1.0 records this state. See [CLAIMS.md](CLAIMS.md#differential-tests) for the other differential tests.
