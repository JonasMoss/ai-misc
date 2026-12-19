# CR-MLE

Experiments in correctly rounded maximum likelihood estimation for the Gamma and Beta distributions, from binary16, binary32 and binary64 data. Each output is the exact MLE of the stored data, rounded separately per coordinate. A separate, smaller track rounds the Gamma shape for a supplied statistic and covers every possible input.

Start with [CLAIMS.md](CLAIMS.md). It defines the contracts (supplied statistic or raw data, strict or rounded interface, nearest or faithful) and lists every claim with its scope and evidence.

| Document | Contents |
| --- | --- |
| [CLAIMS.md](CLAIMS.md) | Vocabulary, claims register, hypotheses, what is not claimed |
| [GAMMA.md](GAMMA.md) | Model and sign tests, the interval reference, the native raw-data fit |
| [BETA.md](BETA.md) | Model, rectangle certificate, coordinate fallback, native raw-data fit |
| [MIXED.md](MIXED.md) | binary16, binary32 and binary64 inputs and outputs for both models |
| [SHAPE.md](SHAPE.md) | Separate track: the Gamma shape for a supplied gap, all binary16 and binary32 inputs |
| [ROUNDING.md](ROUNDING.md) | Exact ties, hypotheses G and B, termination of the strict search |
| [BENCH.md](BENCH.md) | Timings |
| [ROADMAP.md](ROADMAP.md) | Cleanup, precision stages, open questions |
| [reference](reference/README.md) | Python Arb references and the binary32 scan |
| [lean/gamma](lean/gamma/README.md) | Gamma prototype with a Lean arithmetic certificate |

## Try it

After the build below, from the repository root:

    python tools/fit.py 1 4
    python tools/beta.py 0.125 0.25 0.5 0.75
    python tools/mixed.py gamma 32 64 1 4
    python reference/gamma32.py 0x3f800000

The wrappers convert decimal text to the input format first. Pass exact encodings (for example `--hex` in mixed.py) to avoid that step. The last command rounds the Gamma shape for the supplied gap d = 1 (encoding 0x3f800000); the result is 0x3f1d9521.

## Build

Only Windows x64 with Python 3.13, Zig 0.14.1 and the MPFR and GMP files shipped in gmpy2 2.3.2 was tested. In PowerShell from the repository root:

    python -m pip install -r requirements.txt
    python -m pip install --target build/mpdev gmpy2==2.3.2
    ./tools/build.ps1
    ./tools/build_fit.ps1 -MP build/mpdev
    ./tools/build_beta.ps1 -MP build/mpdev
    ./tools/build_mixed.ps1 -MP build/mpdev

Pass `-Zig` with the compiler path if zig is not on PATH. The builders write DLLs to build/ and copy their runtime dependencies beside them; keep them together. Binaries are not tracked. Besides the normal DLLs (gamma, fit, fit_avx2, beta, beta_avx2, mixed) the builders make test-only variants that suppress decisions or bypass filters; [GAMMA](GAMMA.md), [BETA](BETA.md#fallback-tests) and [MIXED](MIXED.md#test-builds) describe them. Do not use those for fits. Do not compile with fast math or floating-point contraction.

An untested Unix build of the Gamma fit with MPFR and GMP development headers is

    cc -std=c11 -O2 -Iinclude -fPIC -shared src/gamma_fit.c -lmpfr -lgmp -o libfit.so

## Tests

Python references, using python-flint:

    python reference/test32.py
    python reference/test_fit.py
    python reference/test_strict.py
    python reference/test_table16.py
    python results/verify.py

The verifier uses only the standard library. It audits range coverage and counts of the archived binary32 scan and does not repeat the scan.

Native libraries, after the build:

    python tools/test_c.py
    python tools/test_fit_c.py
    python tools/test_fast.py
    python tools/test_avx2.py
    python tools/test_beta_c.py
    python tools/test_beta_fast.py
    python tools/test_beta_profile.py
    python tools/test_mixed.py
    python tools/test_half_fast.py
    python tools/test_predict64.py
    python tools/test_independent.py

The last one compares the binary32 raw-data fits with a Decimal reference that shares no code with MPFR or Arb. `python tools/exhaust.py` repeats the full sweep of the binary32 shape function on eight idle-priority threads and writes build/report.json; compare it with [the saved report](results/gamma32-final.json). With Lean 4.37.1 on PATH, `python lean/gamma/test_gamma.py` runs the Lean prototype. Benchmark commands are in [BENCH.md](BENCH.md).
