# Beta

Observations in (0,1), shapes alpha and beta. The [claims register](CLAIMS.md) lists what is claimed here: M3 to M5, M10 and M11 for the mathematics, S5 for the supplied-statistic prototype, R2 for the Arb reference and N2 and N3 for the native fits. [ROUNDING.md](ROUNDING.md) covers exact ties.

## Native raw-data fit

After the [build](README.md#build):

    python tools/beta.py 0.125 0.25 0.5 0.75

This yields alpha 1.56590664 and beta 2.26856589. Input conversion to binary32 happens before estimation. Endpoints and values that round to endpoints are invalid. The C interface takes an array of floats and its size.

    #include "cr_beta_fit.h"
    float sample[] = {0.125f, 0.25f, 0.5f, 0.75f};
    cr_beta_result result;
    unsigned nearest;
    int status = cr_beta_fit_round_f32(sample, 4, &result, &nearest);

| Status | Meaning |
| --- | --- |
| BETA_OK | Both estimates at least faithful, with per-coordinate nearest flags |
| BETA_INVALID | Missing array or destination, empty sample or observation outside (0,1) |
| BETA_CONSTANT | No finite MLE |
| BETA_UNRESOLVED | Unproved nearest rounding in the strict interface, or defensive failure |

Only success writes either output. Bit 1 (value 1) certifies nearest alpha, bit 2 (value 2) nearest beta. A clear bit guarantees either enclosing float, including the extended endpoints zero and positive infinity. The Python equivalent is fit_rounded(xs), returning (alpha, beta, mask). The original cr_beta_fit_f32 and Python fit(xs) remain strict and reject any result with a clear bit. The [supplied-statistic prototype](#supplied-statistic-prototype) has a separate input contract. Rounding the two statistics before fitting can change the result.

## Fast fits

The default beta.dll uses a binary64 filter before the MPFR solve. Use fit_rounded(xs, simd=True) or --simd on an AVX2 machine for beta_avx2.dll. Both export the same C interfaces. The Python wrapper checks AVX2 availability on Windows. Native callers must verify support before loading the vector build. [Timings and reproduction](BENCH.md#beta-fits).

## Rounding argument

Let L and M be the sample means of log(x) and log(1-x). For positive shapes a and b the log likelihood per observation is

    (a-1)L + (b-1)M - log B(a,b).

Its two partial derivatives are

    F = digamma(a+b) - digamma(a) + L
    H = digamma(a+b) - digamma(b) + M.

The [native solver](src/beta_fit.c) computes outward bounds for L and M at 384 bits. In particular 1-x is formed exactly at that precision even for the smallest positive subnormal. The method-of-moments seed and approximate Newton steps only propose a rectangle. A finite difference approximation of trigamma guides the search. Neither convergence nor the accuracy of that approximation is assumed for acceptance.

At the lower left corner both scores must have strictly positive lower bounds. At the upper right both must have strictly negative upper bounds. MPFR rounds the sum a+b and its digamma in the same direction because digamma is increasing. The subtracted digamma term is rounded oppositely.

F increases in b and H increases in a. Therefore the scores point inward on their respective faces. The likelihood attains a maximum on this compact rectangle, and an inward derivative excludes every boundary point. Strict concavity makes the resulting stationary point the unique global maximizer. Indeed the negative Hessian is the covariance matrix of log X and log(1-X) under the fitted model. No nonzero linear combination is constant on (0,1), as differentiation shows.

Each coordinate interval must lie strictly inside a single binary32 rounding cell. The overflow threshold is the midpoint between the largest finite float and 2^128. Exact ties cannot pass this strict check. After at most 96 Newton iterations an unsuccessful rectangle search switches to [coordinate bisection](src/beta_profile.h).

## Validation

[Tests](tools/test_beta_c.py) compare output bits with a [640-bit Arb implementation](reference/beta_fit.py) using library trigamma, log1p and an inverse-information rectangle. Both implementations rely on the same mathematical argument. All 78 fixtures matched, including tight clusters and the two smallest positive subnormals, where the second parameter overflows. Reflection and reversal passed on the example sample. Six rejected samples left the output unchanged. This is a hand analysis backed by tests, not a formal verification.

## Fallback sign test

Fix alpha = x at a rounding boundary and call the second shape y. Swap the sample log means to test beta instead. Let F,H be the scores above. For fixed x, F increases with y while H decreases. Thus the unique zero y(x) of

    K = F-H = psi(y)-psi(x)+L-M

is where the two scores agree. Their common value S(x) lies between F(x,y) and H(x,y) at any trial y. If both signs are positive, the optimal alpha exceeds x. Both negative means the optimal alpha is below x. Otherwise the ordering of the two scores tells us which way to bisect y.

Why this works: set A=psi'(x), B=psi'(y), C=psi'(x+y). The information matrix I has diagonal A-C, B-C and off-diagonal -C. Implicit differentiation gives y'=A/B and

    S'(x) = -det(I)/B < 0.

The unique finite MLE is where S vanishes. Existence follows because exp(L)+exp(M)<1 by strict AM-GM for nonconstant data. Integrating the Beta normalizer over any fixed closed subinterval inside (exp(L),1-exp(M)) shows the log likelihood tends to minus infinity when x+y diverges. For bounded x+y the normalizer diverges if either shape tends to zero.

A binary search on ordered positive float encodings takes at most 31 sign decisions per shape. An inconclusive comparison restarts with more precision (160, 512, 4096 bits). At the last precision an undecided midpoint triggers tests at the two enclosing floats. Strict bracketing permits either neighbor, so we return the even one with its nearest flag clear. At zero and infinity the exterior signs are automatic.

## Why the final precision has headroom

This is a conservative hand bound under the [common assumptions](CLAIMS.md#kinds-of-evidence), not a formal verification of MPFR, compiler behavior or the solver.

1. Every finite positive query x lies in [2^-150,2^128]. Both sample log means lie in [-104,0]. Since psi'(t) exceeds both 1/t and 1/t² by its series, integration shows K changes sign between 2^-152 and 2^282. The lower comparison uses 1/t², the upper uses 1/t. All trial y lie in this bracket.
2. To bound the slope away from zero let m=E[X], t=E[X²], V=t-m² for X distributed as Beta(x,y(x)). Both m and 1-m exceed 2^-435, so V=m(1-m)/(1+x+y)>2^-720. The identity x=m(m-t)/V gives a gradient in (m,t) of 1-norm below 2^855 by the quotient rule (use m(m-t)=xV).
3. Along w=(1,A/B) the derivatives of m and t are covariances of X and X² with Z=log X+(A/B)log(1-X), by differentiating the normalized density. Each is at most sqrt(Var Z) in absolute value. The derivative of x along w is one, so Var Z ≥ 2^-1710. Also Var Z = wᵀ I w = -(1+A/B)S'. From 1/t < psi'(t) ≤ 1/t+1/t², A/B < 2^584. Hence -S' > 2^-2300. Any finite midpoint and adjacent positive endpoint are at least 2^-150 apart. Their S values differ by more than 2^-2450.
4. At 4096 bits the directed relative error of each operation is bounded by 2^-4095. Summing fewer than 2^64 log terms with magnitudes below 104 and dividing gives absolute error below 2^-4000. All positive arguments are at least 2^-152 and below 2^284. The error in x+y is below 2^-3810. On this range psi' is below 2^306 and |psi| below 2^155 (use recurrence at 1 and the harmonic sum). Thus even including rounding the digammas and score arithmetic, each score bound differs from the true score by less than 2^-3490.
5. If the computed intervals overlap and neither common sign is established, both scores are within 2^-3480 of zero. Otherwise the ordering is decisive and the bracket retains y(x). After at most ten exponent splits its endpoints differ by a factor below four. Subsequent arithmetic bisection halves the width up to rounding below 2^-3810 per step. After the 4104 iteration cap, or if the midpoint rounds to an endpoint, the remaining width is below 2^-3800. Since both y derivatives are bounded by 2^307, a final inconclusive sign implies |S(x)| < 2^-3400 in either case.
6. The separation in step 3 is much larger. Thus both finite positive neighbors of an unresolved midpoint must have decisive opposite signs at the last precision. The returned float is faithful even if S at the exact midpoint is zero. BETA_UNRESOLVED remains a defensive check in the rounded API.

## Fallback tests

The test-only beta_profile DLL skips Newton. All 78 raw fixtures agreed with Arb through this route as well. The beta_tie build suppresses selected midpoint decisions after checking the enclosing neighbors. Of 12 fixtures, seven produced two faithful-only results, three produced mixed masks and two kept both nearest flags. Each clear bit was checked against the full independent Arb rectangle. A separate 4096-bit test uses one real sample and constructs symmetric score intervals with an exact root halfway between 1 and its successor. This is synthetic sufficient-statistic data, not evidence that such a tie occurs in a raw binary32 dataset. Use beta.dll or beta_avx2.dll for ordinary fits. The other builds are for testing.

## Binary64 score filter

The [fast path](src/fast_beta.h) uses the same rectangle argument as MPFR. The first and second sample moments, approximate trigammas and up to 24 Newton iterations are proposal machinery. Only the scores at the two opposite corners and strict containment in binary32 rounding cells decide acceptance. Each corner moves 7/8 of the way to the first rounding boundary along the estimated inverse information matrix applied to the componentwise error scales. A failed check restarts from the original data in MPFR. On samples with just two distinct values MPFR groups observations, weighting the directed log bounds by their exact counts and rounding each product outward.

Manual error budget under the [common assumptions](CLAIMS.md#kinds-of-evidence), with separate multiply and add and u = 2^-53:

* The scalar and vector reductions use the [Gamma log polynomial and reduction depth](GAMMA.md#binary64-first-pass). The vector path converts four inputs to doubles before subtracting from one. In either path any rounding of 1-x contributes at most 2u absolute error to its logarithm. The per-log arithmetic allowance is 512u. All exact logs have the same sign. With at most 96 additions along each path plus count conversion and division, each computed mean L differs from its exact value by less than (600 + 120 abs(L))u. The same holds for M.
* Accepted corner coordinates x and y lie between 2^-13 and 2^31. The digamma calculation shifts arguments below 16 up by 16. At the shifted argument z the expansion for log(z)-psi(z) has truncation error bounded by z^-14/12 and Horner error below 80u/z as in the Gamma kernel. The 16 positive reciprocal terms have sum below 1/x+4, with error below 24u times that sum. Including rounding the shift, log evaluation and subtractions, allow (900+40/x)u for psi(x). The same bound applies to psi(y) and to the computed sum argument. Rounding x+y before digamma adds at most 4u(1+1/(x+y)) by the trigamma series bound.
* Combining the two digammas, L, and final subtraction and addition gives an error below 4096u times (1+1/x+abs(L)) in F. The filter requires a strict margin of 8192u times this scale to include slack for evaluating the bound. H uses y and M. The fast path sets both nearest flags only after passing both sign tests at both corners. The argument is conditional on the stated arithmetic model and has not been formally verified.

## Supplied-statistic prototype

[beta32.py](reference/beta32.py) takes exact binary32 values of -mean(log x) and -mean(log(1-x)). The two opposite corners of a box must give strict opposite score signs in both coordinates. Each score increases with the other parameter, so the scores point inward along all faces. Strict concavity gives uniqueness. Both coordinate intervals must fit inside their rounding cells. The prototype may fail to resolve difficult inputs.
