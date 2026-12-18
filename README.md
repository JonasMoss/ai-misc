# CR-MLE

Experiments in correctly rounded maximum likelihood estimation. The primary target is the Gamma shape given an exact positive finite binary32 statistic d. We solve log(a) - digamma(a) = d and round a to binary32, nearest with ties to even. Computing d from observations is a separate problem.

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

## Next experiment

Implement a fast Gamma candidate in C. Compare each returned bit pattern against the reference, recording discrepancies and difficult inputs for regression tests.
