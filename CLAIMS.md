# Claims register

Every claim this repository makes is listed here, with its exact scope and the kind of evidence behind it. Other documents hold the arguments and link here. If a claim is not in this file, the repository does not make it.

## Vocabulary

**Supplied statistic versus raw data.** A raw-data routine takes the observations and computes everything from them exactly. This is the main track. The only supplied-statistic routine is the Gamma shape function, a separate track: it takes the log gap d = log(mean x) - mean(log x) as an exact IEEE value and never sees observations. The two contracts can give different answers, because rounding d first can change the result.

**Exact input.** An IEEE input is the number its encoding denotes. Decimal text is converted first and is not part of any claim. Measurement rounding before storage is not undone.

**Rounding.** Every output is the exact maximum likelihood estimate, a real number, rounded separately per coordinate to the output format. The rounding cell of a format value is bounded by the midpoints to its neighbours. At overflow the upper midpoint is between the largest finite value and 2^emax, and +infinity is the value above it. Zero is the value below the smallest subnormal.

- **Nearest**: round to nearest, ties to even.
- **Faithful**: one of the two format values that enclose the exact estimate, or the estimate itself if it is representable. Zero and +infinity count as enclosing values.

**Rounded interface.** Both native fits always return at least faithful results and report, per coordinate, whether nearest was certified. A clear flag means nearest was not established, not that the result is wrong. The Arb references are strict instead: they return only nearest results and otherwise raise.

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
| M1 | Gamma, positive nonconstant data: the MLE exists and is unique; the shape is the root of G(a) = log a - digamma(a) = d, G is strictly decreasing, rate = shape/mean. A constant sample has no finite MLE | Lean: `existsUnique_mle`, `isMLE_iff`, `not_isMLE_of_const`, `G_strictAntiOn`, `exists_G_eq` | [GammaModel.lean](verify/lean/CrMle/GammaModel.lean), [Digamma.lean](verify/lean/CrMle/Digamma.lean) |
| M2 | Gamma sign tests: at a boundary b, shape > b iff G(b) > d, rate > b iff G(b m) > d, scale > b iff d > G(m/b). Combined with M13: an oracle that reports these tests correctly drives the search to the nearest-even (or, on the last pass, a faithful) shape, rate and scale in any binary format | Lean: `shape_gt_iff`, `rate_gt_iff`, `scale_gt_iff`, `locate_shape`, `locate_rate`, `locate_scale` | [GammaModel.lean](verify/lean/CrMle/GammaModel.lean) |
| M3 | Beta, nonconstant data in (0,1): the log likelihood is strictly concave, and the MLE exists and is unique; it is the positive pair where both scores vanish | Lean: `loglik_strictConcaveOn`, `existsUnique_mle`, `isMLE_iff`, `B_mid_sq_lt` | [BetaModel.lean](verify/lean/CrMle/BetaModel.lean), [BetaInt.lean](verify/lean/CrMle/BetaInt.lean), [BETA](BETA.md#rounding-argument) |
| M4 | Beta rectangle certificate: strictly positive scores at the lower-left corner and strictly negative at the upper-right corner enclose the MLE strictly; a box inside one rounding cell per coordinate then gives the nearest-even words | Lean: `mle_mem_rect`, `rne_of_rect` | [BetaModel.lean](verify/lean/CrMle/BetaModel.lean), [BETA](BETA.md#rounding-argument) |
| M5 | Beta coordinate sign test: if both scores are positive at (s, y) for some y > 0, then alpha > s and beta > y; if both are negative, alpha < s and beta < y. With M13, an oracle that answers only on such evidence drives the search to the nearest-even (or, on the last pass, a faithful) alpha and beta. The identity S'(x) = -det(I)/B, used only by the hand fallback budget of N2, is a hand argument; the Lean separation of N2 avoids it | Lean: `alpha_gt`, `alpha_lt`, `beta_gt`, `beta_lt`, `locate_alpha`, `locate_beta` | [BetaModel.lean](verify/lean/CrMle/BetaModel.lean), [BETA](BETA.md#fallback-sign-test) |
| M6 | The certificates in the vocabulary imply nearest and faithful rounding, including zero, subnormals and overflow. Round to nearest even, defined by cells between midpoints, is the IEEE rule: unique, a nearest finite value, ties to even significand, +∞ from 2^emax (2 - 2^-p) up | Lean: `rne_of_signs`, `faithful_of_signs`, `rne_existsUnique`, `rne_nearest`, `rne_inf_iff`, `even_iff_sig` | [Format.lean](verify/lean/CrMle/Format.lean) |
| M13 | The search `locate` of search.h, transcribed: with any sign oracle whose nonzero answers are correct, a nearest answer is the round-to-nearest-even word and a faithful answer (last pass) is faithful; strict signs at every tested midpoint always give a nearest answer. The value and midpoint formulas of `decode` are exact at p + 1 bits | Lean: `locate_sound`, `locate_decisive`, `decode_val`, `decode_mid`, `mid_bits`. The transcription itself: by reading | [Locate.lean](verify/lean/CrMle/Locate.lean), [Format.lean](verify/lean/CrMle/Format.lean) |
| M7 | For distinct positive rationals r, s: exp(digamma(r) - digamma(s)) is algebraic iff {r, s} = {1/2, 1} | Lean from Baker's theorem as the premise `BakerTheorem` (Baker–Wüstholz, Theorem 2.1, a published theorem rather than a conjecture): `Baker.digammaLemma`, using Gauss's digamma theorem at rationals (`Gauss.gauss`). The converse: `digammaLemma_sharp` | [ROUNDING](ROUNDING.md#an-arithmetic-lemma), [Baker.lean](verify/lean/CrMle/Baker.lean), [Gauss.lean](verify/lean/CrMle/Gauss.lean), [Ties.lean](verify/lean/CrMle/Ties.lean) |
| M8 | Gamma: over all datasets at most one rational exact shape occurs, unless all lie in {1/2, 1} | Lean from M7, hence from Baker, for all positive rational samples: `gamma_rational_shapes` | [ROUNDING](ROUNDING.md#gamma) |
| M9 | Gamma: no exact shape, rate or scale lies on a binary rounding boundary | Conditional on G. Lean from G as the premise `HypG`, for nonconstant positive rational samples: `gamma_no_tie` (none of the three is rational). From Baker alone: a rational shape would make γ transcendental (`gamma_transcendental`) | [ROUNDING](ROUNDING.md#gamma), [GammaTie.lean](verify/lean/CrMle/GammaTie.lean) |
| M10 | Beta, binary inputs: the two exact shapes are not both rational, so at most one coordinate can be a tie. Symmetric samples have no tie | Lean from M7, hence from Baker, for dyadic samples: `beta_not_both_rational`; the symmetric case (a = b, neither rational): `symmetric_no_tie_baker` | [ROUNDING](ROUNDING.md#beta), [BetaSym.lean](verify/lean/CrMle/BetaSym.lean) |
| M11 | Beta: no exact shape lies on a binary rounding boundary | Conditional on B. Lean from B and Baker as premises: `beta_no_tie` | [ROUNDING](ROUNDING.md#beta) |
| M12 | The uncapped strict search terminates with nearest results, in an idealized arbitrary-precision model | Conditional on G for Gamma, on B for Beta (none for symmetric Beta samples). Lean, in a model where pass p evaluates enclosures that become exact as p grows: `strict_terminates`; Gamma from G for rational samples: `GammaTie.strict_shape`, `strict_rate`, `strict_scale`; Beta for dyadic samples from B and Baker as premises: `beta_alpha_B`, `beta_beta_B`. The Lean Beta oracle tries trial sets that eventually reach every interval (finite dyadic grids do), a model of the inner bisection rather than its transcription. Symmetric Beta samples from Baker alone: `BetaSym.strict_alpha`, `strict_beta` | [ROUNDING](ROUNDING.md#conditional-total-correctness-of-the-strict-search), [Strict.lean](verify/lean/CrMle/Strict.lean) |

### Gamma shape function (supplied statistic)

A separate track, documented in [SHAPE.md](SHAPE.md). It is the only place where claims cover every possible input.

| ID | Entry point | Scope | Claim | Status | Evidence |
| --- | --- | --- | --- | --- | --- |
| S1 | [gamma32.py](verify/reference/gamma32.py) | binary32 d to binary32 shape | Nearest for every positive finite d | 1,224,736,768 tail inputs: Lean (`shape_small`, `shape_large`, `tail_words`) proves the shape rounds like r = 1/(2d) or 1/d; that the integer code rounds r: by reading. The other 914,358,271: Exhaustive, trusting python-flint 0.9.0 (Arb) | [tail proof](SHAPE.md#reciprocal-tails), [Tails.lean](verify/lean/CrMle/Tails.lean), [scan](SHAPE.md#scan) |
| S2 | cr_gamma_shape_f32, cr_shape.dll | Same as S1 | Nearest for every positive finite d, on the tested build | Exhaustive: both cell boundaries of every output tested by a binary64 filter, 15,003 decisions escalated to Arb, no mismatch; repeated after the three-library split. Filter error budget: Hand | [SHAPE](SHAPE.md#c-routine), [report](verify/results/gamma32-final.json) |
| S3 | [shape16.py](verify/reference/shape16.py), [shape16.bin](verify/results/shape16.bin) | binary16 d to binary16 shape | Nearest for all 31,743 positive finite d | Exhaustive, trusting Arb (128 bits, rechecked at 256) | [SHAPE](SHAPE.md#binary16) |
| S4 | cr_gamma_shape_f16, cr_shape.dll | Same as S3 | Nearest for all 31,743 positive finite d, on the tested build | Exhaustive: every output equals S3 | [SHAPE](SHAPE.md#c-routine-1) |

Everything from here to the differential tests is the main track: maximum likelihood estimates from raw data.

### Raw data, references

| ID | Entry point | Scope | Claim | Status | Evidence |
| --- | --- | --- | --- | --- | --- |
| R1 | gamma_fit.py from_sample | binary32 data to binary32 shape, rate, scale | Nearest when it returns. Raises at 2048 bits | M1, M2 (Lean) and Arb | [GAMMA](GAMMA.md#interval-reference-from-observations) |
| R2 | [beta_fit.py](verify/reference/beta_fit.py) | binary32 data in (0,1) to binary32 shapes | Nearest when it returns | M4 (Lean) and Arb | [BETA](BETA.md#validation) |
| R3 | [strict.py](verify/reference/strict.py) nearest | binary16, 32 or 64 data to binary16, 32 or 64 outputs, Gamma and Beta | Nearest when it returns. Terminates without max_bits under M12 | M2, M5, M6 (Lean) and Arb. Termination: Conditional (M12, Lean in an idealized model) | [ROUNDING](ROUNDING.md) |
| R4 | [lean/gamma](verify/lean/gamma/README.md) | Rational data to rational intervals for shape and rate | The intervals contain the MLE | Lean: each generated certificate proves that an MLE exists and every MLE lies in the intervals (`check_sound`, `const_sound`) | [lean/gamma](verify/lean/gamma/README.md) |

### Raw data, native fits

All share the assumptions under Kinds of evidence. A set flag means nearest; every successful output is faithful.

| ID | Entry point | Scope | Nearest when flagged | Always faithful | Evidence |
| --- | --- | --- | --- | --- | --- |
| N1 | cr_gamma_fit, cr_gamma.dll and cr_gamma_avx2.dll | binary16, 32 or 64 data to binary16, 32 or 64 shape, rate, scale | Hand: binary64 filter budget, prediction checks and MPFR enclosures | Residual separation 2^-2155 and the decisive neighbour tests: Lean (`sep_mul`, `sep_div`, `binary64_sep`, `decisive`). Error below 2^-5900 at 8192 bits: Hand | [GAMMA](GAMMA.md#native-raw-data-fit), [FORMATS](FORMATS.md) |
| N2 | cr_beta_fit, cr_beta.dll and cr_beta_avx2.dll | binary16, 32 or 64 data in (0,1) to binary16, 32 or 64 shapes | Hand: binary64 filter budget, MPFR rectangle and coordinate enclosures | Score separation above 2^-22300, with the y bracket: Lean (`sep_moment`, `y_bracket`, `beta_sep_data`). Error below 2^-28000 at 32768 bits: Hand | [BETA](BETA.md#native-raw-data-fit), [FORMATS](FORMATS.md#conservative-fallback-budgets) |

### Differential tests

| ID | Test | Compares | Result |
| --- | --- | --- | --- |
| D1 | [test_fit_c.py](verify/tests/test_fit_c.py), [test_beta_c.py](verify/tests/test_beta_c.py), [test_beta_profile.py](verify/tests/test_beta_profile.py), [test_mixed.py](verify/tests/test_mixed.py), [test_predict64.py](verify/tests/test_predict64.py) and the tie builds | N1 and N2 against the Arb references on fixtures in all nine pairs, including subnormals, overflow and forced faithful answers | All agree. The references share the MPFR and Arb family with the native code |
| D3 | [test_fast.py](verify/tests/test_fast.py), [test_avx2.py](verify/tests/test_avx2.py), [test_beta_fast.py](verify/tests/test_beta_fast.py) | Product and AVX2 builds against the MPFR-only reference build: binary16 and binary32 data, every output width, alignment and vector tails | Identical words and masks |
| D2 | [test_independent.py](verify/tests/test_independent.py) | N1 and N2, binary32 to binary32, product, AVX2 and reference builds, against a Decimal reference with its own digamma, trigamma and root finding, sharing no code with MPFR or Arb | Seeds 11 to 16, 1500 rounds each, on the final build: 8,855 Gamma and 8,654 Beta samples, 131,619 nearest outputs, none faithful, closest midpoint margin 5.0e-9 ulp, no failure |

Measurements are in [BENCH](BENCH.md). They carry no correctness claims.

## Not claimed

- No Lean proof of the floating-point rounding budgets of the binary64 filters (their truncation bounds are Lean: the atanh log tail, the Bernoulli bound for G and the shift identity), of MPFR's directed rounding, of the fallback error budgets (both fallback separations are Lean), of Baker's theorem (the premise of M7), of hypotheses G and B, or of any C code. Lean covers both models and their sign tests (M1 to M5), the rounding layer and the search (M6, M13), the tie results M7, M8, M10 and M11 from Baker (M11 also from B), M9 from G, termination of the strict search in an idealized model (M12), the tail inputs of S1, and R4. That the C oracles answer correctly is a hand argument about directed MPFR rounding and error budgets, and that the C search matches its Lean transcription is checked by reading.
- Raw-data fits are not claimed to be nearest for every input. A clear flag is possible in principle, and the tie test builds produce them on purpose.
- No exhaustive test of raw data. Raw arrays have no finite input domain.
- No claim for builds, compilers or platforms other than the tested Windows x64 builds.
- No bound on the working precision needed to resolve near ties, with or without G and B.
- No statistical claim. Correct rounding gives reproducible bits, not better estimates.
