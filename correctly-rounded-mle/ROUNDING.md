# Correct rounding, exact ties and two conditional termination proofs

These are mathematical arguments for [the strict reference](verify/reference/strict.py). They are not machine-checked proofs of the C code. Every result below is proved in Lean, with Baker's theorem and hypotheses G and B as premises ([Gauss.lean](verify/lean/CrMle/Gauss.lean), [Baker.lean](verify/lean/CrMle/Baker.lean), [Ties.lean](verify/lean/CrMle/Ties.lean), [GammaTie.lean](verify/lean/CrMle/GammaTie.lean), [BetaSym.lean](verify/lean/CrMle/BetaSym.lean), [Strict.lean](verify/lean/CrMle/Strict.lean)): Gauss's digamma formula, the lemma below, the Gamma restriction and the Beta theorem from the lemma, the consequences of G and B, the symmetric Beta case and termination of the strict search in an idealized model. Inputs are finite nonconstant arrays of positive binary32 observations, strictly below 1 for Beta. The statements about exact estimates refer to the mathematical MLE, before rounding. All logarithms of positive numbers are real.

## What is conditional?

* A strict rounding-cell certificate is sufficient for nearest rounding without any arithmetic conjecture. This assumes correct enclosures and correct execution.
* Faithful rounding needs no tie conjecture either. See [Gamma](GAMMA.md#why-the-mpfr-fallback-stops) and [Beta](BETA.md#why-the-final-precision-has-headroom) for the separate arguments behind the bounded C fallbacks. Their separation bounds are proved in Lean; their MPFR error budgets are hand arguments.
* For an adaptive algorithm that insists on strict signs, an exact tie can prevent termination. The sufficient hypotheses below exclude such ties. Neither supplies a bound on how many bits are needed to resolve a near tie. They do not upgrade a faithful-only flag in a fixed-cap implementation.

Hypotheses G and B are stated below and nowhere else. The [claims register](CLAIMS.md#hypotheses) lists what depends on them.

## An arithmetic lemma

For distinct positive rationals r,s,

    exp(psi(r) - psi(s)) is algebraic  iff  {r,s} = {1/2,1}.

Here psi is digamma. The following derivation uses [Gauss's digamma formula](https://dlmf.nist.gov/5.4.E19), [the recurrence](https://dlmf.nist.gov/5.5.E2), and Baker's results on [linear independence](https://www.cambridge.org/core/journals/mathematika/article/abs/linear-forms-in-the-logarithms-of-algebraic-numbers-ii/123780AC339E1DAD5460D936F2C863CE) and [nonzero linear forms](https://www.cambridge.org/core/journals/mathematika/article/abs/linear-forms-in-the-logarithms-of-algebraic-numbers-iii/C3A7D8C6F454E237D6A3FBAD8DBD006D). Gauss's formula is proved in Lean as `gauss` in [Gauss.lean](verify/lean/CrMle/Gauss.lean), and the derivation below as `digammaLemma` in [Baker.lean](verify/lean/CrMle/Baker.lean), from the statement of Baker's linear independence theorem (which implies the nonzero-form result) as a premise.

Write r = m + t with 0 < t ≤ 1 and m a nonnegative integer. Then

    psi(r) = -γ + R(r) + P(t) + c(t) π,
    R(r) = sum over j=0,...,m-1 of 1/(t+j).

Here P is an algebraic linear combination of real logarithms of positive algebraic numbers. For t < 1, c(t) = -cot(πt)/2 is algebraic. For t=1 take P=c=0. The analogous decomposition holds for s.

Suppose the exponential in the lemma equals a positive algebraic number. Subtract its real logarithm from the digamma difference. Since π = -i log(-1), the remaining logarithmic part is a linear form in logarithms of algebraic numbers. By Baker a nonzero such form cannot be algebraic. Hence the rational parts R agree and the logarithmic form vanishes.

Also the coefficients of π agree. Indeed, choose a rational basis from the real logarithms involved, discarding zero. Adjoining iπ keeps it rationally independent by imaginary parts. Baker's linear independence theorem makes this list independent over the algebraic numbers as well. This step is essential: pure imaginary versus real alone would not suffice for complex algebraic coefficients.

Cotangent is injective on (0,π). Thus either the two reduced arguments agree, forcing equality of r and s by strict increase of R with m, or one reduced argument is 1 and the other 1/2. In the latter case the rational parts must satisfy

    H_m = 2 sum over j=0,...,n-1 of 1/(2j+1).

For m ≥ 2 the reduced denominator on the left is even. Multiply by lcm(1,...,m): the term for the largest power of two at most m is the only odd summand. The right side has odd denominator. For m=1 equality is impossible too, since the right side is zero or at least two. Thus m=n=0. Conversely psi(1)-psi(1/2)=2 log 2, giving 4 or 1/4. This proves the lemma. No novelty claim is intended.

## Gamma

Let m be the arithmetic mean and g the geometric mean. The shape a satisfies

    psi(a) = log(a g / m).

Both m and g are algebraic, and m is rational. A binary rounding boundary is dyadic. If shape, rate a/m, or scale m/a is on a boundary, then a is rational, and exp(psi(a)) is algebraic.

**Unconditional restriction.** Across all such datasets there can be at most one distinct rational shape, unless all rational shapes belong to {1/2,1}. Otherwise taking the ratio of two algebraic exponentials contradicts the lemma. This does not identify an exceptional shape or prove it exists.

**Sufficient hypothesis G.** Let B be the algebraic linear span of logarithms of nonzero algebraic numbers, allowing iπ. Assume γ is not in Q + B. This is a hypothesis, not a consequence of irrationality or transcendence alone. For comparison see [Murty and Pathak on Baker periods](https://mast.queensu.ca/~murty/Okada-space.pdf). Excluding B alone is a different condition because recurrence contributes a rational shift.

If a were rational, Gauss's formula and the score equation would imply γ belongs to R(a)+B, impossible under G. Hence all three exact estimates are irrational and none can tie. Lean: `gamma_no_tie` in [GammaTie.lean](verify/lean/CrMle/GammaTie.lean), with G as a premise.

There is a curious converse restriction. Any rational shape would imply that γ is transcendental. Indeed R(a) is either zero or at least one, while 0 < γ < 1. Thus γ-R(a) would be a nonzero Baker linear form and therefore transcendental. In particular even the hypothetical algebraicity of γ would suffice to rule out ties. We make no claim that γ is algebraic. Lean: `gamma_transcendental`, from Baker's theorem as a premise.

## Beta

Let g and h be the geometric means of x and 1-x. Both are positive algebraic numbers. Write a,b for the exact shape estimates and s=a+b. The two score equations give

    exp(psi(s)-psi(a)) = 1/g,
    exp(psi(s)-psi(b)) = 1/h.

**Unconditional theorem.** The two exact shapes cannot both be rational. If they were, the lemma forces s=1 and a=b=1/2. Then g=h=1/4. For binary inputs this is impossible: the product of the x values would be 4^(-n), so every x in lowest terms must have odd numerator 1. Applying the same argument to 1-x forces every x=1/2, contradicting g=1/4. Consequently at most one coordinate can be an exact tie. For exactly reflection-symmetric samples uniqueness implies a=b, so neither can tie. Lean: `beta_not_both_rational` and `symmetric_no_tie_baker` in [BetaSym.lean](verify/lean/CrMle/BetaSym.lean).

**What remains.** If only a=q is rational, then both b and q+b are irrational. Gauss's rational formula does not apply to those two arguments. Euler's constant cancels from the differences. A conjecture about γ alone supplies no argument here.

**Sufficient hypothesis B (proposed here, not a named theorem).** For every positive binary32 rounding boundary q and irrational t>0, at least one of

    exp(psi(t)-psi(q)),    exp(psi(t+q)-psi(q))

is transcendental. This is stronger than what the data require. It concerns arbitrary irrational t, without assuming it arises from a dataset. If a=q were tied, the two expressions at t=b would be h/g and 1/g respectively, both algebraic, a contradiction. The other coordinate follows by reflection. We have no proof of B. A weaker sufficient condition need only exclude simultaneous rational powers with the particular product constraints imposed by the sample.

## Conditional total correctness of the strict search

For a positive output, search ordered binary32 encodings including zero and infinity. A test compares the true target with the exact halfway boundary between adjacent outputs. At overflow this boundary is 2^128 - 2^103. Strict signs preserve the true rounding cell. At most 31 decisions isolate it. Failed comparisons restart with doubled working precision.

For Gamma the residual is G(x)-d where G=log-psi is strictly decreasing. For a tested boundary z use x=z, zm or m/z and negate the last residual for scale. For every fixed sample and boundary, convergent interval arithmetic shrinks the enclosure to the exact residual. Under G it is nonzero, so each required sign eventually resolves.

For Beta see [the coordinate sign proof](BETA.md#fallback-sign-test). At each fixed boundary x, bisect in y to equalize the scores. At any x other than the exact shape the common score is nonzero, since a zero would make (x, y) a second maximizer, and under B no boundary is the exact shape. Therefore an open neighborhood of the equalizer has both scores of the same strict sign. The exact search reaches such a neighborhood in finitely many steps. Every earlier trial either already has strict common signs or has strict score ordering, including when one score is zero. At sufficiently high precision the numerical search resolves those finitely many strict decisions by continuity. The initial geometric splits and later arithmetic splits use rounded midpoints converging to the exact trial points. The inner iteration budget grows with precision, so it eventually suffices. For symmetric samples B is unnecessary.

There are only finitely many required outer decisions. Thus in the idealized arbitrary-precision model, with converging Arb enclosures and sufficient resources, nearest() terminates with the correct bits under the corresponding hypothesis. Real machines have finite memory and arithmetic-library limits. Supplying max_bits deliberately allows an inconclusive exception. An unconditional sign certificate for one run is independent of any hypothesis used to argue about all future runs.

[Strict.lean](verify/lean/CrMle/Strict.lean) proves this in Lean for every binary format. Pass p uses enclosures that become exact as p grows. The Gamma searches terminate with the nearest word whenever no boundary is the exact estimate, which is M9. For Beta, Lean shows that at every boundary other than the exact shape some interval of trial points has strict common score signs, and that the search terminates once its trial sets eventually reach every interval. Finite dyadic grids do. The no-tie premise comes from B and the digamma lemma. The inner bisection itself is modelled by these trial sets, not transcribed.

## Run

From verify/reference/ with python-flint installed:

    from strict import nearest
    nearest([0x3f800000, 0x40800000], 'gamma', max_bits=2048)
    nearest([0x3e800000, 0x3f400000], 'beta', max_bits=2048)

Each returns a tuple of output bit patterns and the precision used. Gamma output order is shape, rate, scale. Beta order is alpha, beta. Run python verify/reference/test_strict.py from the repository root for the regression cases.
