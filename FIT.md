# Raw binary32 Gamma fit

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

## Running it

On the development machine run from the repository root:

    python tools/fit.py 1 4
    python tools/fit.py 1 1.0000001192092896

The wrapper first converts Python numbers to float32. Pass exact binary32 values to avoid ambiguity in decimal parsing. The native library uses GMP and MPFR. The original shape-only DLL is independent. On Windows x64 with Zig 0.14.1 and Python 3.13, rebuild from the repo root with:

    python -m pip install --target build/mpdev gmpy2==2.3.2
    ./tools/build_fit.ps1 -MP build/mpdev
    python -m pip install -r requirements.txt
    python tools/test_fit_c.py

Keep the runtime dependencies beside build/fit.dll. The separate forced.dll deliberately suppresses some successful midpoint tests and is for tests only. On Unix a typical library build with development headers installed is:

    cc -std=c11 -O2 -Iinclude -fPIC -shared src/gamma_fit.c -lmpfr -lgmp -o libfit.so

Only the Windows build was tested. This is a correctness-oriented implementation. It evaluates two directed logarithms per observation per pass, with no input-sized scratch space. The caller retains the input array for a potential second pass.

## Why the fallback stops

This is a hand argument assuming standard IEEE binary32 and binary64 with subnormals preserved, a stable input array, sufficient resources, at most 64-bit size_t, and correctly directed [MPFR](https://www.mpfr.org/mpfr-current/mpfr.html) operations with the default exponent range. No fast math. The proof concerns numerical decisions, not runtime resource failures or bugs in dependencies.

1. The positive sample sum is a multiple of 2^-149 below 2^192. Its scaled integer fits 341 bits, so 384 bits suffice even for every partial sum. The count is exact. The directed log sums yield lower and upper bounds for d = log(m) - mean(log x). A nonconstant sample has d > 0.
2. The three sign comparisons are derived in the [README](README.md). For each exact test boundary b, use q=b, b m or m/b. To bound G(q)=log(q)-digamma(q) from below evaluate at an upper bound on q, rounding log down and digamma up. Reverse for the upper bound. All binary32 midpoints, including the overflow threshold, are exact in binary64.
3. Binary search takes at most 31 comparisons per parameter per pass. At 128 bits any ambiguity triggers a new pass at 768 bits. If a midpoint is still unresolved, check the two neighboring values. Strict bracketing proves either is faithful. Choose the even one, without claiming a tie. At zero and infinity positivity and finiteness of the real estimate give the outside signs for free.
4. Here is a conservative separation argument for that last check. A finite positive threshold or midpoint lies in [2^-150,2^128], so 2^-299 ≤ q ≤ 2^278. At 768 bits each nonzero elementary rounding has relative error at most u=2^-767. Each log term has magnitude below 128. Even after fewer than 2^64 additions, the absolute error of a directed average is below 2^75 u by the product bound (1+u)^(n+2)-1 ≤ 2(n+2)u applied to each summand before averaging. Mean division and log plus the final subtraction leave gap error below 2^80 u.
5. The products b times sum or count are exact at 768 bits. The single threshold division gives relative error at most u. For positive q the trigamma series and the trapezoidal bound for the convex function (q+t)^-2 give 1/(2q²) ≤ -G'(q) ≤ 1/q². Thus threshold perturbation changes G by at most 2u/q. Since 0 < G(q) < 1/q and |log q| < 210, the magnitudes of the log, digamma, differences and all rounded approximations are below 2^302. Adding all rounding errors gives absolute error below 2^310 u < 2^-450 for either residual bound.
6. A nonzero finite endpoint and the midpoint have separation at least 2^-26 times the larger of the two. This relative separation is unchanged by positive scaling or inversion. Integrating the derivative bound gives a residual separation of at least 2^-27 / max(q1,q2) ≥ 2^-305. Therefore if the midpoint interval contains zero, the two finite endpoint signs are separated from zero by far more than the error bound. They must resolve in opposite directions. The same argument applies to the one finite positive neighbor at either extreme.

This proves the intended faithful fallback without deciding whether exact halfway cases exist. The implementation and bounds are not mechanically verified. The 768-bit choice is deliberately conservative.
