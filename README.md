# CR-MLE

Experiments in correctly rounded maximum likelihood estimation for the Gamma and Beta distributions, from binary16, binary32 and binary64 data. Each output is the exact MLE of the stored data, rounded separately per coordinate. A separate, smaller track rounds the Gamma shape for a supplied statistic and covers every possible input.

Start with [CLAIMS.md](CLAIMS.md). It defines the contracts (supplied statistic or raw data, nearest or faithful) and lists every claim with its scope and evidence.

## Layout

The product is three C libraries. Everything that checks or measures them is under verify/.

| Library | Header | Contents | Needs |
| --- | --- | --- | --- |
| cr_shape | [cr_shape.h](include/cr_shape.h) | Gamma shape for a supplied gap, binary32 and binary16 | Nothing |
| cr_gamma | [cr_gamma.h](include/cr_gamma.h) | Gamma MLE from raw data, any of 16/32/64 bits in and out | MPFR, GMP |
| cr_beta | [cr_beta.h](include/cr_beta.h) | Beta MLE from raw data, the same nine format pairs | MPFR, GMP |

| Path | Contents |
| --- | --- |
| [src/common](src/common) | IEEE formats, the rounding-cell search, grouping, logarithm and digamma kernels |
| [src/shape](src/shape), [src/gamma](src/gamma), [src/beta](src/beta) | One directory per library |
| [verify/reference](verify/reference/README.md) | Python Arb references and the binary32 shape scan |
| [verify/tests](verify/tests) | Tests, the ctypes binding [cr.py](verify/tests/cr.py) and C test harnesses |
| [verify/bench](verify/bench) | Benchmarks and the classical Newton baselines |
| [verify/results](verify/results) | Archived scan results, the binary16 shape table and measurements |
| [verify/lean](verify/lean/README.md) | Lean 4 and Mathlib: the rounding layer, the search, the Gamma and Beta models, filter truncation bounds, fallback separations, the tie results and strict-search termination (Baker, G and B as premises), and the Gamma prototype with an arithmetic certificate |

| Document | Contents |
| --- | --- |
| [CLAIMS.md](CLAIMS.md) | Vocabulary, claims register, hypotheses, what is not claimed |
| [GAMMA.md](GAMMA.md) | Model and sign tests, the interval reference, the native fit and its budgets |
| [BETA.md](BETA.md) | Model, rectangle certificate, coordinate fallback, the native fit and its budgets |
| [FORMATS.md](FORMATS.md) | Formats, exact boundaries, the shared search, grouping, precision budgets, test builds |
| [SHAPE.md](SHAPE.md) | Separate track: the Gamma shape for a supplied gap |
| [ROUNDING.md](ROUNDING.md) | Exact ties, hypotheses G and B, termination of the strict search |
| [BENCH.md](BENCH.md) | Timings |
| [ROADMAP.md](ROADMAP.md) | Cleanup, precision stages, open questions |

## Try it

After the build below, from the repository root:

    python verify/tests/cr.py gamma 32 32 1 4
    python verify/tests/cr.py beta 32 32 0.125 0.25 0.5 0.75
    python verify/tests/cr.py gamma 16 64 1 4
    python verify/reference/gamma32.py 0x3f800000

cr.py converts decimal text to the input format first; pass `--hex` with exact encodings to avoid that step. The last command rounds the Gamma shape for the supplied gap d = 1 (encoding 0x3f800000); the result is 0x3f1d9521.

## Build

Only Windows x64 with Python 3.13, Zig 0.14.1 and the MPFR and GMP files shipped in gmpy2 2.3.2 was tested. In PowerShell from the repository root:

    python -m pip install -r requirements.txt
    python -m pip install --target build/mpdev gmpy2==2.3.2
    ./build.ps1
    ./build.ps1 -Test

Pass `-Zig` with the compiler path if zig is not on PATH, and `-MP` if MPFR is not in build/mpdev. The script writes build/cr_shape.dll, cr_gamma.dll, cr_gamma_avx2.dll, cr_beta.dll and cr_beta_avx2.dll and copies the runtime DLLs beside them; keep them together. `-Test` adds test-only variants and harnesses, described in [FORMATS](FORMATS.md#test-builds); do not use those for fits. Binaries are not tracked. Do not compile with fast math or floating-point contraction.

An untested Unix build of one library with MPFR and GMP development headers is

    cc -std=c11 -O2 -ffp-contract=off -Iinclude -fPIC -shared src/gamma/gamma.c -lmpfr -lgmp -o libcr_gamma.so

## Tests

Python references, using python-flint:

    python verify/reference/test32.py
    python verify/reference/test_fit.py
    python verify/reference/test_strict.py
    python verify/reference/test_table16.py
    python verify/results/verify.py

The verifier uses only the standard library. It audits range coverage and counts of the archived binary32 scan and does not repeat the scan.

Native libraries, after `./build.ps1 -Test`:

    python verify/tests/test_c.py
    python verify/tests/test_shape16.py
    python verify/tests/test_fit_c.py
    python verify/tests/test_fast.py
    python verify/tests/test_avx2.py
    python verify/tests/test_beta_c.py
    python verify/tests/test_beta_fast.py
    python verify/tests/test_beta_profile.py
    python verify/tests/test_mixed.py
    python verify/tests/test_predict64.py
    python verify/tests/test_independent.py

The last one compares the binary32 fits with a Decimal reference that shares no code with MPFR or Arb. `python verify/tests/exhaust.py` repeats the full sweep of the binary32 shape function on eight idle-priority threads and writes build/report.json; compare it with [the saved report](verify/results/gamma32-final.json). With elan installed, `lake build` in verify/lean checks the Lean proofs (see its [README](verify/lean/README.md)), and `python verify/lean/gamma/test_gamma.py` runs the Lean prototype. Benchmark commands are in [BENCH.md](BENCH.md).

## License

Public domain under [CC0 1.0](LICENSE): to the extent possible under law, the authors waive all copyright and related rights. CC0 does not license patents.
