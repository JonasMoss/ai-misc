# Gamma shape function

A separate track from the rest of the repository. The input is not data but the supplied statistic d = log(mean x) - mean(log x) as an exact IEEE value, and the output is the Gamma shape a solving G(a) = log(a) - digamma(a) = d, rounded to nearest, ties to even. The domain of d is finite in each format, so here, and only here, the claims cover every possible input: S1 to S3 in the [claims register](CLAIMS.md#gamma-shape-function-supplied-statistic).

This is not the shape of the MLE of any particular binary32 sample. Rounding d to a format first can change the result; the [raw-data fit](GAMMA.md#native-raw-data-fit) never rounds d. G and its strict decrease are derived in [GAMMA.md](GAMMA.md#model).

## Binary32

For an exact positive finite binary32 statistic d we solve log(a) - digamma(a) = d and round a to binary32. Computing d from observations is a different problem, handled by the [raw-data fit](GAMMA.md#native-raw-data-fit).

### Reference

[gamma32.py](verify/reference/gamma32.py) rounds the unique positive solution of G(x) = d to nearest binary32, ties to even, for exact positive finite binary32 d. No rate, NaN, signed zero or negative input handling. Output may overflow to positive infinity.

A binary64 approximation guesses a bin. The two boundaries are exact binary64 midpoints, using 2^128 as the successor at overflow. FLINT Arb evaluates G at these points with increasing precision. Strict opposite signs certify the bin. A wrong guess leads to a bracketed binary search. If even 1280 bits cannot resolve a sign, raise an error, never assume a tie. There is no all-input termination proof. See https://flintlib.org/doc/arb.html and https://dlmf.nist.gov/5.9 .

### Reciprocal tails

The argument below is proved in Lean ([Tails.lean](verify/lean/CrMle/Tails.lean)): for every binary32 word d ≤ 2^-51 the root rounds like 1/(2d), and for every d ≥ 2^58 like 1/d. The Lean proof uses weaker bounds than Binet's, 1/(2x) ≤ G(x) ≤ 1/(2x-1) and G(x) ≤ 1/x. They come from the series G(x) = Σ (1/(x+m) - log(1 + 1/(x+m))) and the inequalities 2(y-1)/(y+1) ≤ log y ≤ (y - 1/y)/2 for y ≥ 1. The integer rounding of r in gamma32.py and in the C routine is checked by reading and tests, not in Lean.

Binet's integral gives 1/(2x) < G(x) < 1/(2x)+1/(12x²).
Also G(x)<1/x by the recurrence and ψ(x+1)>log x (integrate log against the Gamma(x+1,1) density and use strict Jensen on the reciprocal). Therefore the solution is strictly between 1/(2d) and 1/d.

* For d ≤ 2^-51 put r=1/(2d). Substituting r+1 in the upper bound gives G(r+1)<d. Thus x-r<1 and (x-r)/r<2^-50.
* For d ≥ 2^58 put r=1/d. By recurrence G(x)=1/x+log x-ψ(1+x), and ψ(1+x)<ψ(2)<1. Since x>1/(2d), (r-x)/r < (log(2d)+1)/d < 2^-50 (the bound decreases with d).

Neither interval can include any rounding boundary. Write r=2^k/M with positive integer M<2^24. Every positive binary32 midpoint including the overflow threshold is B=N·2^j with odd 1<N<2^25. The first midpoint at zero is far below r (r>2^-128). If j>k then B≥3·2^(k+1)>2r. Otherwise B-r=2^j(NM-2^(k-j))/M, and NM is not a power of two because N>1 is odd, so |B-r|≥2^j/M. Hence |B-r|/r≥2^(j-k)=B/(NMr)≥1/(2NM)>2^-50 whenever B≥r/2, since NM<2^49. Boundaries with B<r/2 are farther than r/2. So every boundary is more than 2^-50 r from r, while the solution is closer. The code rounds r using integer division and remainder.

The argument covers 1,224,736,768 inputs analytically. The remaining 914,358,271 were scanned (see the [scan](#scan)); that part relies on Arb and the implementation, not on Lean. Tests recheck sampled outputs using the same Arb library at 320 bits.

### Scan

| Method | Inputs |
| --- | ---: |
| Reciprocal shortcut, analytical argument | 1,224,736,768 |
| Arb midpoint checks resolved at 80 bits | 882,570,206 |
| Arb midpoint checks resolved after increasing to 128 bits | 31,788,065 |
| Total | 2,139,095,039 |

The [tail proof](#reciprocal-tails) and the scan together cover the positive finite domain. The scan had no unresolved inputs. These precision counts describe this algorithm, not a lower bound on precision or a proof about a future C implementation. The archive contains chunk summaries only. It cannot identify the closest rounding midpoint or reconstruct every output.

[Chunk summaries](verify/results/chunks.jsonl) combine 13,936 checkpoint records. The [initial range](verify/reference/scan-3f800000-3f900000.jsonl) is separate. [Final status](verify/results/status.json) is a snapshot.

To rerun the parallel scan on Windows, use python verify/reference/scan_all.py. It reuses the initial range and resumes local checkpoints. It starts with four idle-priority workers on a fresh checkout. Edit verify/reference/workers.txt to select 0 (pause) through 8 workers. To independently recompute the initial range run scan.py from an empty working directory with arguments 0x3f800000 0x3f900000.

### C routine

[cr_gamma_shape_f32](src/shape/shape.c) in build/cr_shape.dll ([cr_shape.h](include/cr_shape.h)) takes a positive finite binary32 statistic and returns a binary32 shape. Input 1 gives bits 0x3f1d9521. The compiled Windows DLL passed a complete input sweep using midpoint filtering and Arb escalation. The error analysis below is manual. Correct rounding on other builds requires retesting.

The initial reciprocal shape is w=d(1+1/(1+d)). Five approximate Newton steps solve G(1/w)=d using a Bernoulli expansion, recurrence and a reduced logarithm series. The reciprocal tails follow the [tail proof](#reciprocal-tails). The [first sweep](verify/results/gamma32-before.json) found five one-step errors, now corrected by input bits and covered by tests. Mismatch rows are input, observed output and reference output bits. The initial harness compiled the candidate inline and used a different screening threshold.

The second sweep called the exported function on 2,139,095,039 inputs. It escalated 15,003 decisions to the reference, with zero mismatches. The sweep was repeated on build/cr_shape.dll after the split into three libraries (the source is unchanged, now compiled at -O2 rather than -O3): again 15,003 escalations and no mismatch. The 32 closest recorded residuals are tuples of relative absolute score residual, input bits, answer bits and lower neighbor bits of the tested boundary. Residual is not a distance in output ULPs.

Timings are in [BENCH.md](BENCH.md#gamma-shape-function).

### Error budget of the filter

The harness tests both adjacent rounding boundaries of the proposed output. For the reciprocal tails, multiplying a binary32 input by a midpoint takes at most 49 significant bits and is exact in binary64. Overflow uses the midpoint between the largest finite float and 2^128. Elsewhere the harness tests the sign of G(x)-d at each midpoint x. The following conservative error budget explains the filter. Its truncation bounds are proved in Lean; the floating-point rounding counts are not machine checked.

- For y ≥ 16 the Bernoulli series through y^-12 has truncation error below y^-14/12 (Lean: `G_bernoulli` in [Enclosures.lean](verify/lean/CrMle/Enclosures.lean)): the expansion is a strict lower bound and adding y^-14/12 gives a strict upper bound. This is less than 2^-55/y. The Horner evaluation is dominated by 1/(2y). With unit roundoff u=2^-53, expanding the polynomial gives fewer than 64 rounding factors along each term including repeated powers of the reciprocal. The sum of absolute terms is below 1/y. Allow 80u/y including truncation.
- For x < 16 shift to y=x+16. The input x is an exact midpoint. The shift and denominators x+j may round. The 16 positive reciprocals sum to at most 1/x+4. Allow 24u times this bound for denominator rounding, division and summation. Rounding y changes exact G(y) by less than 2u/y since 0 < -G'(y) ≤ 1/y², in the integrated form 0 ≤ G(x)-G(y) ≤ 1/x-1/y for x ≤ y (Lean: `G_lip`). The shift identity is `G_shift`.
- The logarithm reduction is exact apart from arithmetic after extracting the exponent. The reduced argument is in [0.75,1.5), so |z| ≤ 1/5. The omitted tail after degree 23 is below 2(1/5)^25/(25(1-1/25)) (Lean: `log_poly`). Subtraction from 1 is exact. Each term of the expanded Horner evaluation has fewer than 128 rounding factors including the division forming z and rounded coefficients. The absolute series sums to less than 0.41. For exponents of magnitude at most 61, including multiplication by rounded log 2 and final addition, allow 256u absolute error per log.
- Combining the terms and final additions fits inside the screening allowance 2048u times (d + 1/x + indicator(x<16)). This includes slack for rounding the allowance itself. If either sign is too close to call, use Arb. The C filter shares logarithm code with the solver. The result is conditional on this error budget and the floating-point environment, not an independent Arb evaluation of every input.

The sweep assumes IEEE round-to-nearest, ties to even, gradual underflow, binary64 intermediate operations and no floating-point contraction or fast math. No promises for invalid inputs, exception flags or other rounding modes.

## Binary16

Run python verify/reference/shape16.py 0x0e00. The standalone lookup needs only Python's standard library and [the 63,486-byte table](verify/results/shape16.bin). Entry k-1 is a little-endian uint16 containing the rounded shape for positive finite binary16 gap word k. Zero, negative, infinite and NaN inputs are excluded.

[Generation](verify/reference/table16.py) uses strict midpoint signs at 128 bits and rechecks every cell at 256 bits, including monotonicity and overflow. This covers 31,743 possible inputs to the one-variable function, not raw datasets. Both checks rely on Arb. The [double-rounding test](verify/reference/test_table16.py) compares every entry with the separately rounded binary32 result narrowed to half. Exactly three input words differ: 3584, 11580 and 29678. For gap 0x0e00 the direct result is 1365. The binary32 result is 1365.5, which rounds to 1366 on conversion to half.

### C routine

[cr_gamma_shape_f16](src/shape/shape.c) takes a binary16 gap encoding and returns a binary16 shape encoding. It runs the same Newton iteration as the binary32 routine in binary64 and rounds the reciprocal straight to binary16, never through binary32, so the double rounding above cannot occur. Binary16 gaps lie in [2^-24, 65504], inside the Newton range, so no tail formulas are needed. [test_shape16.py](verify/tests/test_shape16.py) compares it with the table on all 31,743 inputs: every output matches. That is an exhaustive check of the tested build against the Arb table, not an error analysis of the routine.
