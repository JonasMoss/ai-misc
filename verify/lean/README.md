# Lean

A Lake project on Lean 4.37.1 and Mathlib v4.37.1. Install [elan](https://github.com/leanprover/elan), then from this folder:

    lake exe cache get
    lake build

The first command downloads Mathlib's prebuilt files (about 7 GB under .lake). The build checks every proof; a successful build with no `sorry` warning is the claim.

| File | Contents | Claims |
| --- | --- | --- |
| [CrMle/Format.lean](CrMle/Format.lean) | Binary formats from their fields, word values, midpoints, round to nearest even and faithful rounding of reals, and the sign certificates | [M6](../../CLAIMS.md#mathematics), the `decode` formulas of M13 |
| [CrMle/Locate.lean](CrMle/Locate.lean) | The rounding-cell search of `src/common/search.h`, transcribed, and its soundness for any correct sign oracle | [M13](../../CLAIMS.md#mathematics) |
| [gamma](gamma/README.md) | Gamma MLE prototype with a rational arithmetic certificate | R4 |

Read the definitions in Format.lean before the theorems: `val`, `mid`, `IsRNE` and `Faithful` are what the theorems are about. `binary16`, `binary32` and `binary64` are checked against the +∞ encodings in `src/common/ieee.h`.

Lean covers mathematics, not the binaries. The sign oracles of the C code (directed MPFR enclosures and the binary64 filters) are assumed correct when they answer nonzero; that is the hand error budget in [FORMATS](../../FORMATS.md). The models themselves (M1 to M5) are next.
