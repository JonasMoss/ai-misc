# CR-MLE

[🤖 Claims](CLAIMS.md) · [🤖 Benchmarks](BENCH.md) · [🤖 Lean proofs](verify/lean/README.md) · [🤖 Build](BUILD.md)

Correctly rounded maximum likelihood for the Gamma and Beta distributions. Each estimate is the exact MLE, rounded to the nearest floating-point number. The algorithms were designed and implemented by GPT 6.3 Astra Light, and run about as fast as uncertified Newton–Raphson fits!

## What's this about? 

The Gamma and Beta MLEs are unique real numbers for any sample with at least two distinct values. Software returns an approximation that depends on the algorithm, its starting value, its stopping rule, and the order of its arithmetic. Two reasonably sound programs can disagree, and you can't tell which one is right. With correct rounding, exactly one floating-point number is nearest to the true MLE, so any correct implementation, on any machine, returns the same bits. IEEE 754 requires this for + − × ÷ and √. [MPFR](https://www.mpfr.org) does it at any precision, and [CORE-MATH](https://core-math.gitlabpages.inria.fr/) and [RLIBM](https://people.cs.rutgers.edu/~sn349/rlibm/) do it for exp, log, sin and friends. In statistics the point is reproducibility.

## Speed

Exactness sounds like it needs high-precision arithmetic, but it mostly doesn't. To round correctly you only need to know which side of each rounding boundary the MLE lies on, and plain double precision settles that almost every time. High precision is needed only when the MLE sits extremely close to a boundary.

**Time per fit.** Intel i7-12700 (1-core), single-precision data and estimates, against the Newton fits of [univariateML](https://github.com/JonasMoss/univariateML/tree/v1.5.0) 1.5.0 translated to C:

| n | Gamma, univariateML | Gamma, this | Beta, univariateML | Beta, this |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 0.19 µs | 0.44 µs | 1.2 µs | 0.64 µs |
| 1,000 | 3.9 µs | 6.1 µs | 8.2 µs | 7.1 µs |
| 1,000,000 | 3.8 ms | 5.8 ms | 7.6 ms | 6.8 ms |

The univariateML fits are bespoke profile likelihood implementations. In contrast, `MASS::fitdistr` gets about five correct digits on ordinary Gamma samples and can return half the MLE on samples of two; `stats::nlm` does about as badly.

## Details

- Every estimate is within one float step of the exact MLE. Each fit reports whether it is certified to be the nearest. In every test of the shipped libraries it was, including 131,619 estimates checked against an independent reference.
- The mathematics is proved in [🤖 Lean](verify/lean/README.md): existence and uniqueness of the MLE, the side-of-the-boundary tests and the rounding logic. The C code is not formally proved, with error bounds from hand analysis, backed by tests.
- Half, single and double precision data and estimates. Tested on Windows x64.

## License

Public domain under [CC0 1.0](LICENSE).
