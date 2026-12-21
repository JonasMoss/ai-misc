# Beta

Observations in (0,1), shapes alpha and beta. The [claims register](CLAIMS.md) lists what is claimed here: M3 to M5, M10 and M11 for the mathematics, R2 for the Arb reference and N2 for the native fit. [ROUNDING.md](ROUNDING.md) covers exact ties, and [FORMATS.md](FORMATS.md) the search and precision budgets shared with Gamma.

## Native raw-data fit

[cr_beta.h](include/cr_beta.h) has the same contract as [cr_gamma_fit](GAMMA.md#native-raw-data-fit): n packed IEEE words of 16, 32 or 64 bits, each an exact observation strictly between 0 and 1, and alpha and beta rounded separately to 16, 32 or 64 bits.

    #include "cr_beta.h"
    const float sample[] = {0.125f, 0.25f, 0.5f, 0.75f};
    cr_result r;
    int status = cr_beta_fit(sample, 4, 32, 32, &r);
    /* On CR_OK: r.bits[0] alpha, r.bits[1] beta; bit 1 of r.nearest
       certifies alpha nearest-even, bit 2 beta. */

This gives alpha 1.56590664 and beta 2.26856589, both nearest. An observation equal to 0 or 1, or outside, is CR_INVALID; a constant sample is CR_CONSTANT. A clear nearest bit guarantees one of the two enclosing encodings, counting zero and +infinity. There is no strict interface any more: a caller that needs nearest checks the bits.

    python verify/tests/cr.py beta 32 32 0.125 0.25 0.5 0.75

Three routes decide, in order. Each certifies or hands over; none narrows what the next checks.

1. **Binary64 two-corner filter**, when input and output both have at most 32 bits. [Budget below](#binary64-score-filter).
2. **MPFR passes** at 160, 384, 1024, 2304, 4608, 8192, 16384 and 32768 bits, each from the raw data. A pass first tries the [rectangle certificate](#rounding-argument) on a Newton proposal, which certifies both coordinates at once, then the [coordinate search](#fallback-sign-test) one shape at a time.
3. **Faithful fallback** on the 32768-bit pass only, [argued below](#why-the-final-precision-has-headroom).

build/cr_beta_avx2.dll exports the same function with a vector reduction for binary32 input; native callers must check for AVX2 first. [Timings](BENCH.md#beta).

## Rounding argument

Let L and M be the sample means of log(x) and log(1-x). For positive shapes a and b the log likelihood per observation is

    (a-1)L + (b-1)M - log B(a,b).

Its two partial derivatives are

    F = digamma(a+b) - digamma(a) + L
    H = digamma(a+b) - digamma(b) + M.

Each [MPFR pass](src/beta/beta.c) computes outward bounds for L and M at its precision, with log1p(-x) so that 1-x is never rounded first. The [rectangle step](src/beta/rectangle.h) proposes by Newton's method in MPFR from the method-of-moments seed, with a finite-difference trigamma. Neither convergence nor the accuracy of any of this is assumed for acceptance.

At the lower left corner both scores must have strictly positive lower bounds. At the upper right both must have strictly negative upper bounds. MPFR rounds the sum a+b and its digamma in the same direction because digamma is increasing. The subtracted digamma term is rounded oppositely.

F increases in b and H increases in a. Therefore the scores point inward on their respective faces. The likelihood attains a maximum on this compact rectangle, and an inward derivative excludes every boundary point. Strict concavity makes the resulting stationary point the unique global maximizer. Indeed the negative Hessian is the covariance matrix of log X and log(1-X) under the fitted model. No nonzero linear combination is constant on (0,1), as differentiation shows.

Each coordinate interval must lie strictly inside a single rounding cell of the output format; at the top, the overflow threshold bounds the cell of the largest finite value. Exact ties cannot pass this strict check.

The rectangle is a box (a, b) ± 2^-j (1/A, 1/B) around the Newton iterate, with A = ψ'(a), B = ψ'(b), C = ψ'(a+b) and j from 13 in steps of 16 while j + 24 is below the pass precision. The shape matters: near the MLE the scores at the lower corner are about (A-C) r_a - C r_b and (B-C) r_b - C r_a for radii r_a, r_b, and both are positive exactly when C/(A-C) < r_a/r_b < (B-C)/C. With r_a/r_b = B/A both inequalities reduce to AB > C(A+B), which is det(I) > 0. The whole rounding cell, by contrast, fails when the cell is thin across the correlation of the two estimates, and did on ordinary samples. If no box passes within a few Newton steps, the pass goes on to the coordinate search.

The model facts of this section and the next are proved in Lean ([M3 to M5](CLAIMS.md#mathematics)), by a different route in two places. Strict concavity comes from log-convexity of B instead of the covariance matrix. Cauchy–Schwarz on the Beta integral gives B(midpoint)² < B(p) B(q), with equality only if t^α (1-t)^β is constant on (0,1), which forces α = β = 0. No trigamma is needed. Existence comes from a rectangle. When exp(L) + exp(M) < 1, both scores are positive at (ε, ε) for small ε, since ψ(2ε) - ψ(ε) ≥ 1/(2ε). They are negative at R(u, 1-u) for large R and any u strictly between exp(L) and 1 - exp(M), since log(t-1) ≤ ψ(t) ≤ log t. The maximum over the closed rectangle cannot lie on its boundary, so it is a stationary point and, by concavity, the MLE.

## Validation

[Tests](verify/tests/test_beta_c.py) compare output bits with a [640-bit Arb implementation](verify/reference/beta_fit.py) using library trigamma, log1p and an inverse-information rectangle. Both implementations rely on the same mathematical argument. All 78 fixtures matched, including tight clusters and the two smallest positive subnormals, where the second parameter overflows. Reflection and reversal passed on the example sample. Six invalid or constant samples were refused without writing the output, and so were three invalid widths. The arithmetic is a hand analysis backed by tests. The model facts it relies on are proved in Lean, the C code is not.

## Fallback sign test

Fix alpha = x at a rounding boundary and call the second shape y. Swap the sample log means to test beta instead. Let F,H be the scores above. For fixed x, F increases with y while H decreases. Thus the unique zero y(x) of

    K = F-H = psi(y)-psi(x)+L-M

is where the two scores agree. Their common value S(x) lies between F(x,y) and H(x,y) at any trial y. If both signs are positive, the optimal alpha exceeds x. Both negative means the optimal alpha is below x. Otherwise the ordering of the two scores tells us which way to bisect y.

Why this works: set A=psi'(x), B=psi'(y), C=psi'(x+y). The information matrix I has diagonal A-C, B-C and off-diagonal -C. Implicit differentiation gives y'=A/B and

    S'(x) = -det(I)/B < 0.

The Lean proof of the sign test does not use S'. Suppose both scores are positive at (x, y) but alpha ≤ x. If beta ≤ y, the gradient inequality makes (x, y) a second maximizer, which uniqueness forbids. If beta > y, then F(alpha, beta) ≥ F(x, beta) > F(x, y) > 0, because F does not increase in its first argument (ψ is concave) and strictly increases in its second. This contradicts F(alpha, beta) = 0. The negative case and the tests for beta are symmetric. The derivative identity is still what the budget in the next section uses.

The unique finite MLE is where S vanishes. Existence follows because exp(L)+exp(M)<1 by strict AM-GM for nonconstant data. Integrating the Beta normalizer over any fixed closed subinterval inside (exp(L),1-exp(M)) shows the log likelihood tends to minus infinity when x+y diverges. For bounded x+y the normalizer diverges if either shape tends to zero.

A binary search on ordered positive encodings takes at most 64 sign decisions per shape. An inconclusive comparison restarts from the data with more precision. At the last precision, 32768 bits, an undecided midpoint triggers tests at the two enclosing encodings. Strict bracketing permits either neighbor, so we return the even one with its nearest flag clear. At zero and infinity the exterior signs are automatic.

## Why the final precision has headroom

This is a conservative hand bound under the [common assumptions](CLAIMS.md#kinds-of-evidence), not a formal verification of MPFR, compiler behavior or the solver. It is written for binary32 data and outputs at 4096 bits, the setting of the earlier binary32 library, where the numbers are easier to follow. [FORMATS.md](FORMATS.md#conservative-fallback-budgets) carries the same steps through for every format pair, which is why the last pass is at 32768 bits.

1. Every finite positive query x lies in [2^-150,2^128]. Both sample log means lie in [-104,0]. Since psi'(t) exceeds both 1/t and 1/t² by its series, integration shows K changes sign between 2^-152 and 2^282. The lower comparison uses 1/t², the upper uses 1/t. All trial y lie in this bracket.
2. To bound the slope away from zero let m=E[X], t=E[X²], V=t-m² for X distributed as Beta(x,y(x)). Both m and 1-m exceed 2^-435, so V=m(1-m)/(1+x+y)>2^-720. The identity x=m(m-t)/V gives a gradient in (m,t) of 1-norm below 2^855 by the quotient rule (use m(m-t)=xV).
3. Along w=(1,A/B) the derivatives of m and t are covariances of X and X² with Z=log X+(A/B)log(1-X), by differentiating the normalized density. Each is at most sqrt(Var Z) in absolute value. The derivative of x along w is one, so Var Z ≥ 2^-1710. Also Var Z = wᵀ I w = -(1+A/B)S'. From 1/t < psi'(t) ≤ 1/t+1/t², A/B < 2^584. Hence -S' > 2^-2300. Any finite midpoint and adjacent positive endpoint are at least 2^-150 apart. Their S values differ by more than 2^-2450.
4. At 4096 bits the directed relative error of each operation is bounded by 2^-4095. Summing fewer than 2^64 log terms with magnitudes below 104 and dividing gives absolute error below 2^-4000. All positive arguments are at least 2^-152 and below 2^284. The error in x+y is below 2^-3810. On this range psi' is below 2^306 and |psi| below 2^155 (use recurrence at 1 and the harmonic sum). Thus even including rounding the digammas and score arithmetic, each score bound differs from the true score by less than 2^-3490.
5. If the computed intervals overlap and neither common sign is established, both scores are within 2^-3480 of zero. Otherwise the ordering is decisive and the bracket retains y(x). After at most ten exponent splits its endpoints differ by a factor below four. Subsequent arithmetic bisection halves the width up to rounding below 2^-3810 per step. After the 4104 iteration cap, or if the midpoint rounds to an endpoint, the remaining width is below 2^-3800. Since both y derivatives are bounded by 2^307, a final inconclusive sign implies |S(x)| < 2^-3400 in either case.
6. The separation in step 3 is much larger. Thus both finite positive neighbors of an unresolved midpoint must have decisive opposite signs at the last precision. The returned float is faithful even if S at the exact midpoint is zero. CR_UNRESOLVED remains a defensive check.

The separation of steps 2 and 3 is proved in Lean ([BetaSep.lean](verify/lean/CrMle/BetaSep.lean)) by a route that needs neither trigamma nor the implicit function. Let p=(x,y) and p'=(x',y') be two equal-score points, m their midpoint and σ=(x'-x)+(y'-y). The gradient inequality of the concave log likelihood at p and p', toward m, gives (S-S')σ ≥ 2 log(B(p)B(p')/B(m)²). The defect B(p')-B(m)²/B(p) is exactly the integral of (√k_p' - c√k_p)² with c=B(m)/B(p), where k is the Beta kernel. Testing that function against √k_p h, where h is the Stein operator of Beta(x,y) applied to t-E_m[t], gives B(p') ≥ B(m)²/B(p)·(1+K) with K=σ²Var_m(t)²/(4(1/4+x+y)²). Only quadratic Beta moments enter, through B(a+1,b)=a/(a+b)·B(a,b). Hence (S-S')σ ≥ 2 log(1+K). With E_p[h²] in place of the sup bound (1/4+x+y)², this is within a factor of six of the true difference in every consistent regime checked with Arb; the Lean proof keeps the cruder sup bound, which suffices. On the binary64 bracket of [FORMATS](FORMATS.md#conservative-fallback-budgets) a crude evaluation gives S-S' > 2^-22300, weaker than the hand 2^-18000 but still far above the 2^-28000 error bound. The y bracket is also Lean (`y_bracket`): ψ(y)-ψ(x) equals the difference of the mean logs, and G = log - ψ is antitone with (1/a-1/b)/2 ≤ G(a)-G(b). So `beta_sep_data` applies to every sample of binary64 values in (0,1). The error bound stays a hand argument.

## Fallback tests

The test builds are described in [FORMATS](FORMATS.md#test-builds). The reference build (MPFR coordinate search only) agrees with Arb on all 78 binary32 fixtures. The tie build turns every nearest answer into the faithful answer the last pass would give, and each such output is checked against the whole Arb rectangle of [beta_fit.py](verify/reference/beta_fit.py). A harness builds score bounds with an exact root halfway between 1 and its successor and runs the last pass on it; this is synthetic sufficient-statistic data, not evidence that such a tie occurs in raw data.

## Binary64 score filter

The [fast path](src/beta/fast.h) and its [candidate](src/beta/candidate.h) use the same rectangle argument as MPFR. The first and second sample moments, approximate trigammas and up to 24 Newton iterations are proposal machinery. Only the scores at the two opposite corners and strict containment in binary16 or binary32 rounding cells decide acceptance. Each corner moves 7/8 of the way to the first rounding boundary along the estimated inverse information matrix applied to the componentwise error scales. A failed check restarts from the original data in MPFR.

Manual error budget under the [common assumptions](CLAIMS.md#kinds-of-evidence), with separate multiply and add and u = 2^-53:

* The scalar and vector reductions use the [Gamma log polynomial and reduction depth](GAMMA.md#binary64-first-pass). The vector path converts four inputs to doubles before subtracting from one. In either path any rounding of 1-x contributes at most 2u absolute error to its logarithm. The per-log arithmetic allowance is 512u. All exact logs have the same sign. With at most 96 additions along each path plus count conversion and division, each computed mean L differs from its exact value by less than (600 + 120 abs(L))u. The same holds for M.
* Accepted corner coordinates x and y lie between 2^-13 and 2^31. The digamma calculation shifts arguments below 16 up by 16. At the shifted argument z the expansion for log(z)-psi(z) has truncation error bounded by z^-14/12 (Lean: `G_bernoulli`, with the shift `psi_shift`) and Horner error below 80u/z as in the Gamma kernel. The 16 positive reciprocal terms have sum below 1/x+4, with error below 24u times that sum. Including rounding the shift, log evaluation and subtractions, allow (900+40/x)u for psi(x). The same bound applies to psi(y) and to the computed sum argument. Rounding x+y before digamma adds at most 4u(1+1/(x+y)) by the trigamma series bound.
* Combining the two digammas, L, and final subtraction and addition gives an error below 4096u times (1+1/x+abs(L)) in F. The filter requires a strict margin of 8192u times this scale to include slack for evaluating the bound. H uses y and M. The fast path sets both nearest flags only after passing both sign tests at both corners. The argument is conditional on the stated arithmetic model and has not been formally verified.
