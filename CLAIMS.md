# Claims register

Every claim this repository makes is listed here, with its exact scope and the kind of evidence behind it. Other documents hold the arguments and link here. If a claim is not in this file, the repository does not make it.

## Vocabulary

**Supplied statistic versus raw data.** A supplied-statistic routine takes a sufficient statistic as an exact IEEE value, for example the Gamma log gap d = log(mean x) - mean(log x), and never sees observations. A raw-data routine takes the observations and computes everything from them exactly. The two contracts give different answers: rounding a statistic before fitting can change the result.

**Exact input.** An IEEE input is the number its encoding denotes. Decimal text is converted first and is not part of any claim. Measurement rounding before storage is not undone.

**Rounding.** Every output is the exact maximum likelihood estimate, a real number, rounded separately per coordinate to the output format. The rounding cell of a format value is bounded by the midpoints to its neighbours. At overflow the upper midpoint is between the largest finite value and 2^emax, and +infinity is the value above it. Zero is the value below the smallest subnormal.

- **Nearest**: round to nearest, ties to even.
- **Faithful**: one of the two format values that enclose the exact estimate, or the estimate itself if it is representable. Zero and +infinity count as enclosing values.

**Strict versus rounded interface.** A strict interface returns only nearest results and otherwise fails. A rounded interface always returns at least faithful results and reports, per coordinate, whether nearest was certified. A clear flag means nearest was not established, not that the result is wrong.

**Certificate.** Strict signs of a strictly monotone residual at both midpoints of a cell certify nearest rounding. Strict signs at the two enclosing format values certify faithful rounding. A sign is strict when an outward-rounded enclosure excludes zero.

## Kinds of evidence

| Status | Meaning |
| --- | --- |
| Lean | Checked by the Lean kernel |
| Hand | A written proof that no machine has checked |
| Conditional | A hand proof that assumes hypothesis G or B below |
| Exhaustive | Every input of a finite domain was computed. Trusts the named library and the harness |
| Differential | Agreement with another implementation on chosen or random inputs |
| Measurement | Timings on one machine. No correctness content |

Hand proofs about native code also assume: IEEE binary16, binary32 and binary64 with subnormals, round to nearest in binary64, no contraction, reassociation or fast math, correct directed MPFR operations with the default exponent range, an input array that does not change during the call, fewer than 2^64 observations and enough memory. Only the Windows x64 builds made with Zig 0.14.1 were tested.

## Hypotheses

Two unproved hypotheses appear in this repository. [ROUNDING.md](ROUNDING.md) states them precisely and is the only place they are stated.

- **G**: Euler's constant is not in Q + B, where B is the algebraic span of logarithms of algebraic numbers.
- **B**: a transcendence statement about pairs of digamma differences at binary rounding boundaries.

They are used for exactly one purpose: termination of a search that refuses to stop until every sign is strict (M12). Nothing else depends on them. In particular every certified nearest output, every faithful fallback and every unconditional tie restriction holds without them. They give no bound on the working precision needed.

## Register

### Mathematics

| ID | Claim | Status | Evidence |
| --- | --- | --- | --- |
| M1 | Gamma, positive nonconstant data: the MLE exists and is unique; the shape is the root of G(a) = log a - digamma(a) = d, G is strictly decreasing, rate = shape/mean. A constant sample has no finite MLE | Hand | [GAMMA](GAMMA.md#model) |
| M2 | Gamma sign tests: at a boundary b, shape > b iff G(b) > d, rate > b iff G(b m) > d, scale > b iff d > G(m/b) | Hand | [GAMMA](GAMMA.md#sign-tests) |
| M3 | Beta, nonconstant data in (0,1): the log likelihood is strictly concave, and the MLE exists and is unique | Hand | [concavity](BETA.md#rounding-argument), [existence](BETA.md#fallback-sign-test) |
| M4 | Beta rectangle certificate: strictly positive scores at the lower-left corner and strictly negative at the upper-right corner enclose the MLE | Hand | [BETA](BETA.md#rounding-argument) |
| M5 | Beta coordinate sign test: with one shape fixed at x and the other equalizing the scores, the common score S satisfies S'(x) = -det(I)/B < 0 | Hand | [BETA](BETA.md#fallback-sign-test) |
| M6 | The certificates in the vocabulary imply nearest and faithful rounding, including zero, subnormals and overflow | Hand, not yet written out in one place | [ROUNDING](ROUNDING.md#conditional-total-correctness-of-the-strict-search) |
| M7 | For distinct positive rationals r, s: exp(digamma(r) - digamma(s)) is algebraic iff {r, s} = {1/2, 1} | Hand, using Baker's theorems | [ROUNDING](ROUNDING.md#an-arithmetic-lemma) |
| M8 | Gamma: over all datasets at most one rational exact shape occurs, unless all lie in {1/2, 1} | Hand, using M7 | [ROUNDING](ROUNDING.md#gamma) |
| M9 | Gamma: no exact shape, rate or scale lies on a binary rounding boundary | Conditional on G | [ROUNDING](ROUNDING.md#gamma) |
| M10 | Beta, binary inputs: the two exact shapes are not both rational, so at most one coordinate can be a tie. Symmetric samples have no tie | Hand, using M7 | [ROUNDING](ROUNDING.md#beta) |
| M11 | Beta: no exact shape lies on a binary rounding boundary | Conditional on B | [ROUNDING](ROUNDING.md#beta) |
| M12 | The uncapped strict search terminates with nearest results, in an idealized arbitrary-precision model | Conditional on G for Gamma, on B for Beta (none for symmetric Beta samples) | [ROUNDING](ROUNDING.md#conditional-total-correctness-of-the-strict-search) |

### Supplied statistic

| ID | Entry point | Scope | Claim | Status | Evidence |
| --- | --- | --- | --- | --- | --- |
| S1 | [gamma32.py](reference/gamma32.py) | binary32 d to binary32 shape | Nearest for every positive finite d | 1,224,736,768 tail inputs: Hand. The other 914,358,271: Exhaustive, trusting python-flint 0.9.0 (Arb) | [tail proof](GAMMA.md#reciprocal-tails), [scan](GAMMA.md#scan) |
| S2 | cr_gamma_shape_f32, gamma.dll | Same as S1 | Nearest for every positive finite d, on the tested build | Exhaustive: both cell boundaries of every output tested by a binary64 filter, 15,003 decisions escalated to Arb, no mismatch. Filter error budget: Hand | [GAMMA](GAMMA.md#c-routine), [report](results/gamma32-final.json) |
| S3 | [shape16.py](reference/shape16.py), [shape16.bin](results/shape16.bin) | binary16 d to binary16 shape | Nearest for all 31,743 positive finite d | Exhaustive, trusting Arb (128 bits, rechecked at 256) | [MIXED](MIXED.md#gamma-shape-table-for-a-supplied-binary16-gap) |
| S4 | gamma_fit.py from_summary | binary32 mean and d to binary32 shape, rate, scale | Nearest when it returns. Raises at 2048 bits | Hand (M2) and Arb | [GAMMA](GAMMA.md#interval-reference-from-observations) |
| S5 | [beta32.py](reference/beta32.py) | binary32 -mean(log x) and -mean(log(1-x)) to binary32 shapes | Nearest when it returns. May fail on hard inputs | Hand (M4) and Arb | [BETA](BETA.md#supplied-statistic-prototype) |

### Raw data, references

| ID | Entry point | Scope | Claim | Status | Evidence |
| --- | --- | --- | --- | --- | --- |
| R1 | gamma_fit.py from_sample | binary32 data to binary32 shape, rate, scale | Nearest when it returns. Raises at 2048 bits | Hand (M1, M2) and Arb | [GAMMA](GAMMA.md#interval-reference-from-observations) |
| R2 | [beta_fit.py](reference/beta_fit.py) | binary32 data in (0,1) to binary32 shapes | Nearest when it returns | Hand (M4) and Arb | [BETA](BETA.md#validation) |
| R3 | [strict.py](reference/strict.py) nearest | binary16, 32 or 64 data to binary16, 32 or 64 outputs, Gamma and Beta | Nearest when it returns. Terminates without max_bits under M12 | Hand and Arb. Termination: Conditional | [ROUNDING](ROUNDING.md) |
| R4 | [lean/gamma](lean/gamma/README.md) | Rational data to rational intervals for shape and rate | The intervals contain the MLE | The rational inequalities: Lean. Their implication for the MLE: Hand | [lean/gamma](lean/gamma/README.md) |

### Raw data, native rounded interfaces

All share the assumptions under Kinds of evidence. A set flag means nearest; every successful output is faithful.

| ID | Entry point | Scope | Nearest when flagged | Always faithful | Evidence |
| --- | --- | --- | --- | --- | --- |
| N1 | cr_gamma_fit_f32, fit.dll and fit_avx2.dll | binary32 data to binary32 shape, rate, scale | Hand: binary64 filter budget and MPFR enclosures | Hand: residual separation 2^-305 against error below 2^-450 at 768 bits | [GAMMA](GAMMA.md#native-raw-data-fit) |
| N2 | cr_beta_fit_round_f32, beta.dll and beta_avx2.dll | binary32 data in (0,1) to binary32 shapes | Hand: binary64 filter budget and MPFR rectangle | Hand: separation 2^-2450 against error below 2^-3400 at 4096 bits | [BETA](BETA.md#why-the-final-precision-has-headroom) |
| N3 | cr_beta_fit_f32 | Strict version of N2 | Returns BETA_UNRESOLVED instead of an unflagged result | Not applicable | [BETA](BETA.md#native-raw-data-fit) |
| N4 | cr_fit_mixed, mixed.dll | binary16, 32 or 64 data to binary16, 32 or 64 outputs, Gamma and Beta | Hand: filters and MPFR enclosures | Hand: 8192 bits for Gamma, 32768 for Beta | [MIXED](MIXED.md#conservative-fallback-budgets) |

### Differential tests

| ID | Test | Compares | Result |
| --- | --- | --- | --- |
| D1 | [test_fit_c.py](tools/test_fit_c.py), [test_beta_c.py](tools/test_beta_c.py), [test_mixed.py](tools/test_mixed.py) and the forced and tie builds | N1 to N4 against the Arb references on fixtures, including subnormals, overflow and forced fallbacks | All agree. The references share the MPFR and Arb family with the native code |
| D2 | [test_independent.py](tools/test_independent.py) | N1, N2 and N4 (32 to 32) against a Decimal reference with its own digamma, trigamma and root finding, sharing no code with MPFR or Arb | Seeds 11 to 16, 1500 rounds each: no failure (see the script for counts) |

Measurements are in [BENCH](BENCH.md). They carry no correctness claims.

## Not claimed

- No Lean proof of any rounding claim, any special-function bound or any C code. Lean today only checks rational inequalities for R4.
- Raw-data fits are not claimed to be nearest for every input. A clear flag is possible in principle, and the forced and tie test builds produce them on purpose.
- No exhaustive test of raw data. Raw arrays have no finite input domain.
- No claim for builds, compilers or platforms other than the tested Windows x64 builds.
- No bound on the working precision needed to resolve near ties, with or without G and B.
- No statistical claim. Correct rounding gives reproducible bits, not better estimates.
