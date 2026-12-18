# Beta MLE from raw binary32 observations

From the repository root, with the Windows build present:

    python tools/beta.py 0.125 0.25 0.5 0.75

This yields alpha 1.56590664 and beta 2.26856589. Input conversion to binary32 happens before estimation. Endpoints and values that round to endpoints are invalid. The C interface takes an array of floats and its size.

    #include "cr_beta_fit.h"
    float sample[] = {0.125f, 0.25f, 0.5f, 0.75f};
    cr_beta_result result;
    int status = cr_beta_fit_f32(sample, 4, &result);

| Status | Meaning |
| --- | --- |
| BETA_OK | Both estimates certified nearest binary32, possibly +infinity on overflow |
| BETA_INVALID | Missing array or destination, empty sample or observation outside (0,1) |
| BETA_CONSTANT | No finite MLE |
| BETA_UNRESOLVED | Search or certification limit reached |

Only success writes the output. The prototype has no faithful fallback yet. No universal success claim is made. The [summary prototype](reference/beta32.py) has a separate input contract. Rounding the two statistics before fitting can change the result.

## Reproduce on Windows x64

With Python 3.13 and Zig 0.14.1:

    python -m pip install --target build/mpdev gmpy2==2.3.2
    python -m pip install -r requirements.txt
    ./tools/build_beta.ps1 -MP build/mpdev
    python tools/test_beta_c.py
    python reference/test_beta.py

The builder creates build/beta.dll and copies its dependencies. The DLL requires MPFR with its normal exponent range and standard IEEE formats with subnormals preserved. Do not use fast math.

## Rounding argument

Let L and M be the sample means of log(x) and log(1-x). For positive shapes a and b the log likelihood per observation is

    (a-1)L + (b-1)M - log B(a,b).

Its two partial derivatives are

    F = digamma(a+b) - digamma(a) + L
    H = digamma(a+b) - digamma(b) + M.

The [native solver](src/beta_fit.c) computes outward bounds for L and M at 384 bits. In particular 1-x is formed exactly at that precision even for the smallest positive subnormal. The method-of-moments seed and approximate Newton steps only propose a rectangle. A finite difference approximation of trigamma guides the search. Neither convergence nor the accuracy of that approximation is assumed for acceptance.

At the lower left corner both scores must have strictly positive lower bounds. At the upper right both must have strictly negative upper bounds. MPFR rounds the sum a+b and its digamma in the same direction because digamma is increasing. The subtracted digamma term is rounded oppositely.

F increases in b and H increases in a. Therefore the scores point inward on their respective faces. The likelihood attains a maximum on this compact rectangle, and an inward derivative excludes every boundary point. Strict concavity makes the resulting stationary point the unique global maximizer. Indeed the negative Hessian is the covariance matrix of log X and log(1-X) under the fitted model. No nonzero linear combination is constant on (0,1), as differentiation shows.

Each coordinate interval must lie strictly inside a single binary32 rounding cell. The overflow threshold is the midpoint between the largest finite float and 2^128. Exact ties cannot pass this strict check. The solver tries at most 96 Newton iterations and reports an unresolved fit on failure.

## Validation

[Tests](tools/test_beta_c.py) compare output bits with a [640-bit Arb implementation](reference/beta_fit.py) using library trigamma, log1p and an inverse-information rectangle. Both implementations rely on the same mathematical argument. All 78 fixtures matched, including tight clusters and the two smallest positive subnormals, where the second parameter overflows. Reflection and reversal passed on the example sample. Six rejected samples left the output unchanged. This is a hand analysis backed by tests, not a formal verification.
