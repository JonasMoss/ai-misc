# Gamma MLE with a Lean arithmetic certificate

Use Python 3.13 and Lean 4.37.1 on PATH.

    python gamma_mle.py 1 2 3 4 5 --digits 12 --out Run1.lean
    lean Run1.lean
    python test_gamma.py

Choose a fresh filename on each run. Inputs are exact positive decimal numbers or fractions. The model is an unshifted Gamma distribution with shape a and rate b. The terminal prints rounded midpoints and exact rational endpoints. The last five arguments of GammaMLE.check are the shape endpoints, rate endpoints and maximum absolute interval width 10^(-digits). This is numerical uncertainty only.

Python proposes a bracket by decimal bisection. Lean recomputes rational bounds and checks strict inequalities by kernel reduction. For a constant sample Lean checks positivity and equality of the entries. Read the generated theorem to check its inputs. The analytic proof below is on paper. Lean does not formalize the special-function identities or the statistical conclusion.

## Why the check works

Write m for the sample mean. Up to additive constants the log likelihood per observation is
a log b - log Γ(a) + (a-1) mean(log x) - b m.
For each positive a its unique maximum over b is a/m. Substitution gives the profile derivative
G(a) - d, where G(a)=log a - ψ(a), ψ is the digamma function and d=mean(log(m/x)).
G is strictly decreasing since ψ'(a)=sum over integers j≥0 of 1/(a+j)^2 exceeds the corresponding integral 1/a. Thus strict opposite signs at the endpoints prove the unique global maximum lies between them. Multiplication by m checks the rate bounds. For constant observations d=0 and Stirling's formula gives profile log likelihood growing as (log a)/2 plus a bounded term, so no finite MLE exists.

## Rational bounds used by Check.lean

Reduce a positive log argument to [1,2] by inversion and powers of two. Binary lengths give the exponent up to one correction. With z=(x-1)/(x+1), use the first 21 terms of 2 atanh z. Since 0≤z≤1/3, the omitted tail is bounded by
2 (1/3)^43 / (43 (1-1/9)) < 10^-20.
The radius budgets this error for the reduced argument and every copy of log 2.

Set y=a+20. The digamma recurrence gives
G(a)=log(a/y)+sum_{j=0}^{19} 1/(a+j)+G(y).
By the differentiated Binet formula,
G(y)=1/(2y)+2 integral from 0 to infinity of u/((u²+y²)(exp(2πu)-1)) du.
Expand 1/(1+v) through -v^5 with v=(u/y)^2. The remainder v^6/(1+v) is positive and bounded by v^6. Integrating the powers via
2 integral u^(2k-1)/(exp(2πu)-1) du = |B_(2k)|/(2k)
over the positive half-line gives, with t=1/y²,

    H = 1/(2y)+t/12-t²/120+t³/252-t⁴/240+t⁵/132-691t⁶/32760
    H < G(y) < H+t⁷/12.

The checker compares the lower bound at the left endpoint to the upper bound on d, and conversely at the right endpoint.

## Limits

Small-sample prototype. Fixed series lengths and precision may fail for nearly constant data, extreme scales or tight tolerances. A failed check means no certificate was produced. Try fewer digits. The checker does not prove input parsing, terminal formatting or termination of the search.
