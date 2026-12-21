# CR-MLE

Maximum likelihood for the Gamma and Beta distributions, correctly rounded: each estimate is the exact MLE of your data, rounded to the nearest floating-point number. A proof of concept, not a package.

> Your estimate should be a function of your data, not of your software.

## Why

The MLE of a dataset is a definite real number. Software returns an approximation of it, and the approximation depends on the algorithm: its starting value, its stopping rule, the order of its arithmetic. Two sound programs can disagree in the last digits, and neither can tell you whether its own last digit is right.

Correct rounding removes that freedom. Exactly one floating-point number is nearest to the true MLE, and that is the answer, so any correct implementation on any machine returns the same bits. IEEE 754 already requires this for + − × ÷ and √, and newer math libraries do it for exp, log and sin. This repository shows that a whole statistical fit can be done the same way, and cheaply.

## How good is the usual method?

Good, mostly. We translated the Gamma and Beta fits of the R package [univariateML](https://cran.r-project.org/package=univariateML) to C, fixed one bug, tightened its tolerance, and compared it with the exact answer in single precision:

- On 517 ordinary samples, Newton's method was wrong once, by one float step.
- On 200 nearly constant samples (values between 1 and 1.0002), the Gamma fit was wrong 196 times, some by hundreds of thousands of steps. The textbook statistic log(mean x) − mean(log x) loses almost every digit there.
- The correctly rounded fits were right every time.

A careful Newton fit is the good case. The general-purpose route in R is much rougher. On the same 200 ordinary Gamma samples, `MASS::fitdistr` missed the single-precision answer every time: its median relative error was about 10⁻⁵, roughly five correct digits, and one estimate in ten was off by more than 7%. On samples of two observations it can return half the MLE, because it starts at the method-of-moments estimate and the optimizer stops before moving. Plain `nlm` on the log-likelihood does a little better, at five to six digits.

The difference is not that Newton's method is bad. It is that this method is guaranteed, and reports when it is.

## Speed

Time per fit on one core of an Intel i7-12700, single-precision data and estimates:

| n | Gamma, univariateML | Gamma, this | Beta, univariateML | Beta, this |
| ---: | ---: | ---: | ---: | ---: |
| 10 | 0.19 µs | 0.44 µs | 1.2 µs | 0.64 µs |
| 1,000 | 3.9 µs | 6.1 µs | 8.2 µs | 7.1 µs |
| 1,000,000 | 3.8 ms | 5.8 ms | 7.6 ms | 6.8 ms |

The trick is that the MLE is never computed to many digits. Rounding only needs to know which side of each rounding boundary the MLE lies on, and ordinary double precision settles that almost every time. High-precision arithmetic ([MPFR](https://www.mpfr.org)) is called only when the MLE sits extremely close to a boundary, and then a fit can take a few milliseconds. Double-precision estimates always go through MPFR and are several hundred times slower. At large n both methods spend most of their time on logarithms of the data, so the comparison there is partly between log implementations. Details: [BENCH.md](BENCH.md).

## What is guaranteed

- Every estimate is within one float step of the exact MLE, and each fit reports whether it is certified to be the nearest. In every test so far it was, including 131,619 estimates checked against a reference that shares no code with this one.
- The mathematics is proved in [Lean](verify/lean/README.md): existence and uniqueness of the MLE, the side-of-the-boundary tests and the rounding logic. The C code is not proved; its error bounds are hand analysis, backed by tests.
- Gamma and Beta only. Half, single and double precision data and estimates. Tested only on Windows x64.

Every claim, with its exact scope and evidence, is in [CLAIMS.md](CLAIMS.md). Building and testing: [BUILD.md](BUILD.md).

## Try it

After the [build](BUILD.md#build):

    python verify/tests/cr.py gamma 32 32 1 4
    python verify/tests/cr.py beta 32 32 0.125 0.25 0.5 0.75

The first fits a Gamma to the sample {1, 4} and prints the shape, rate and scale as single-precision numbers (shape 2.3941667, rate 0.95766664, scale 1.0442047), each marked nearest.

## License

Public domain under [CC0 1.0](LICENSE).
