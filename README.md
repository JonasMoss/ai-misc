# CR-MLE

Experiments in correctly rounded maximum likelihood estimation for binary16, binary32 and binary64 data.

- [Precision roadmap](ROADMAP.md) tracks the work from half precision to double.
- [Mixed-precision fits](MIXED.md) support all nine input/output pairs for Gamma and Beta, including binary32 observations with binary64 results.

- [Gamma milestone](GAMMA.md) includes the shape function, raw-data scalar and AVX2 fits, and their validation scope.
- [Beta](BETA.md) fits both shapes directly from raw data with per-coordinate rounding flags, a faithful fallback and a separate Arb reference.

## Gamma shape function

For an exact positive finite binary32 statistic d, the target is the Gamma shape. We solve log(a) - digamma(a) = d and round a to binary32, nearest with ties to even. Computing d from observations is a separate problem.

## Reproduce the checks

Use Python 3.13 in a virtual environment. Run from the repository root.

    python -m pip install -r requirements.txt
    python reference/gamma32.py 0x3f800000
    python reference/test32.py
    python reference/test_beta.py
    python results/verify.py

Input 0x3f800000 is 1. Its expected output is 0x3f1d9521. The verifier uses only the standard library and audits range coverage and counts. It does not repeat the numerical scan.

## Gamma binary32 results

| Method | Inputs |
| --- | ---: |
| Reciprocal shortcut, analytical argument | 1,224,736,768 |
| Arb midpoint checks resolved at 80 bits | 882,570,206 |
| Arb midpoint checks resolved after increasing to 128 bits | 31,788,065 |
| Total | 2,139,095,039 |

The [derivation](reference/README.md) and the scan together cover the positive finite domain. The scan had no unresolved inputs. These precision counts describe this algorithm, not a lower bound on precision or a proof about a future C implementation. The archive contains chunk summaries only. It cannot identify the closest rounding midpoint or reconstruct every output.

[Chunk summaries](results/chunks.jsonl) combine 13,936 checkpoint records. The [initial range](reference/scan-3f800000-3f900000.jsonl) is separate. [Final status](results/status.json) is a snapshot.

To rerun the parallel scan on Windows, use python reference/scan_all.py. It reuses the initial range and resumes local checkpoints. It starts with four idle-priority workers on a fresh checkout. Edit reference/workers.txt to select 0 (pause) through 8 workers. To independently recompute the initial range run scan.py from an empty working directory with arguments 0x3f800000 0x3f900000.

## Other experiments

- [Beta](reference/beta32.py) takes exact binary32 negative means of log x and log(1-x). The two opposite corners of a box must give strict opposite score signs in both coordinates. Each score increases with the other parameter, so the scores point inward along all faces. Strict concavity gives uniqueness. Both coordinate intervals must fit inside their rounding cells. The prototype may fail to resolve difficult inputs.
- [Gamma](lean/gamma/README.md) and [Cauchy](lean/cauchy/README.md) take raw observations and produce Lean arithmetic certificates for absolute error bounds. Their analytic implications are hand proofs. These experiments are separate from the binary32 scan.

With Lean 4.37.1 on PATH, run python lean/gamma/test_gamma.py and python lean/cauchy/test_mle.py.

## Experimental C implementation

[cr_gamma_shape_f32](src/gamma.c) takes a positive finite binary32 statistic and returns a binary32 shape. Input 1 gives bits 0x3f1d9521. The compiled Windows DLL passed a complete input sweep using midpoint filtering and Arb escalation. The error analysis below is manual. Correct rounding on other builds requires retesting.

### Reproduce on Windows x64

Use Zig 0.14.1 and Python with the dependencies above. In PowerShell from the repository root run

    ./tools/build.ps1
    python tools/test_c.py
    python tools/exhaust.py

Pass the compiler path as the first argument to build.ps1 if needed. The build produces build/gamma.dll and a test harness in build/check.dll. The sweep uses eight idle-priority threads on Windows and writes build/report.json. Compare it with [the saved report](results/gamma32-final.json). Use IEEE round-to-nearest, ties to even, gradual underflow, binary64 intermediate operations and no floating-point contraction or fast math. No promises for invalid inputs, exception flags or other rounding modes.

### Algorithm and measurements

The initial reciprocal shape is w=d(1+1/(1+d)). Five approximate Newton steps solve G(1/w)=d using a Bernoulli expansion, recurrence and a reduced logarithm series. The reciprocal tails follow the reference derivation. The [first sweep](results/gamma32-before.json) found five one-step errors, now corrected by input bits and covered by tests. Mismatch rows are input, observed output and reference output bits. The initial harness compiled the candidate inline and used a different screening threshold.

The second sweep called the exported function on 2,139,095,039 inputs. It escalated 15,003 decisions to the reference, with zero mismatches. The 32 closest recorded residuals are tuples of relative absolute score residual, input bits, answer bits and lower neighbor bits of the tested boundary. Residual is not a distance in output ULPs.

Single-thread median elapsed times in ns per call on an i7-12700, seven batches of 262,144 consecutive inputs per starting point, including indirect call and output write:

| First input bits | ns |
| --- | ---: |
| 0x10000000 | 3.25 |
| 0x38000000 | 65.99 |
| 0x3f800000 | 234.13 |
| 0x50000000 | 229.68 |

### What the sweep checks

The harness tests both adjacent rounding boundaries of the proposed output. For the reciprocal tails, multiplying a binary32 input by a midpoint takes at most 49 significant bits and is exact in binary64. Overflow uses the midpoint between the largest finite float and 2^128. Elsewhere the harness tests the sign of G(x)-d at each midpoint x. The following conservative error budget explains the filter and is not machine checked.

- For y ≥ 16 the Bernoulli series through y^-12 has truncation error below y^-14/12 by the [Binet argument](lean/gamma/README.md). This is less than 2^-55/y. The Horner evaluation is dominated by 1/(2y). With unit roundoff u=2^-53, expanding the polynomial gives fewer than 64 rounding factors along each term including repeated powers of the reciprocal. The sum of absolute terms is below 1/y. Allow 80u/y including truncation.
- For x < 16 shift to y=x+16. The input x is an exact midpoint. The shift and denominators x+j may round. The 16 positive reciprocals sum to at most 1/x+4. Allow 24u times this bound for denominator rounding, division and summation. Rounding y changes exact G(y) by less than 2u/y since the trigamma series gives 0 < -G'(y) ≤ 1/y².
- The logarithm reduction is exact apart from arithmetic after extracting the exponent. The reduced argument is in [0.75,1.5), so |z| ≤ 1/5. The omitted tail after degree 23 is below 2(1/5)^25/(25(1-1/25)). Subtraction from 1 is exact. Each term of the expanded Horner evaluation has fewer than 128 rounding factors including the division forming z and rounded coefficients. The absolute series sums to less than 0.41. For exponents of magnitude at most 61, including multiplication by rounded log 2 and final addition, allow 256u absolute error per log.
- Combining the terms and final additions fits inside the screening allowance 2048u times (d + 1/x + indicator(x<16)). This includes slack for rounding the allowance itself. If either sign is too close to call, use Arb. The C filter shares logarithm code with the solver. The result is conditional on this error budget and the floating-point environment, not an independent Arb evaluation of every input.

## From observations to Gamma shape, rate and scale

Run these from the repository root with python-flint installed.

    python reference/gamma_fit.py 0x3f800000 0x40800000
    python reference/test_fit.py

The example is the sample [1, 4]. The CLI accepts hexadecimal binary32 encodings to avoid an implicit decimal conversion. Each row gives the name, exact output bits, decimal display and largest working precision requested for that search. Mean comparisons use exact fractions.

The Python module [gamma_fit](reference/gamma_fit.py) provides two distinct contracts. Both return dictionaries mapping names to (binary32 bits, working precision).

* from_summary(mean_bits, gap_bits) treats both positive finite statistics as exact and returns shape, rate and scale.
* from_sample(words) treats observations as exact positive finite binary32 values. It also reports rounded mean and gap, for display only. Empty and constant samples are rejected. A constant sample has no finite MLE.

Let m be the exact arithmetic mean, and d = log(m) - mean(log x). The usual sufficient statistics at fixed n are sum(x) and sum(log x). We keep an exact rational sum of the dyadic observations. For each distinct x use the exact ratio r=x/m and t=r-1. Since mean(t)=0,

    d = mean(t - log(1+t)).

Each contribution is nonnegative. For r near one, Arb evaluates log1p(t). For small r we evaluate log(r) directly to avoid losing r in 1+t. Interval precision increases on inconclusive signs. Repeated values are grouped and each precision's gap is cached. This reference uses memory proportional to the number of distinct observations.

Write a for the exact solution of G(a)=d. At a positive rounding boundary b the following expressions are positive exactly when the target exceeds b.

| Target | Sign test |
| --- | --- |
| Shape a | G(b) - d |
| Rate a/m | G(b m) - d |
| Scale m/a | d - G(m/b) |

These tests follow from strict decrease of G. Midpoints and threshold products or quotients are formed as exact fractions before conversion to Arb. Binary search includes the zero/subnormal and finite/overflow boundaries. Exact mean ties use even parity. Unresolved interval comparisons raise ArithmeticError at the 2048-bit limit, including possible exact ties. The input space has not been exhaustively tested. This is an interval reference, separate from the C shape-only routine.

For [1,4], rate and scale round to 0x3f7529a4 and 0x3f85a880. Computing them from binary32 shape instead gives 0x3f7529a5 and 0x3f85a87f. For [1,2], rounding d before inversion changes shape from 0x410a74b3 to 0x410a74b4. The tests cross-check with the identity d = log(m^n/product(x))/n and 640-bit Arb evaluations.

## Native raw-data estimator

[Raw binary32 Gamma fit](FIT.md) implements separate faithful and nearest-even guarantees for shape, rate and scale with a bounded two-pass MPFR algorithm. Run python tools/fit.py 1 4 after building the native fit library.
See [single-thread timings and reproducibility notes](BENCH.md) for the optimized binary64 filter and MPFR fallback.
On AVX2-capable Windows machines use python tools/fit.py --simd 1 2 3 4 to select the vectorized DLL.
The [Beta benchmark](BENCH.md#beta-fits) covers scalar and AVX2 filters. Try python tools/beta.py --simd 0.125 0.25 0.5 0.75.
See [exact ties and conditional termination](ROUNDING.md) for the mathematical results and the adaptive nearest-only reference, and [the Beta Newton comparison](BENCH.md#native-beta-newton-comparison) for paired timings.
