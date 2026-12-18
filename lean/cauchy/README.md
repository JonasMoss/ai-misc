# Joint Cauchy maximum likelihood

Run from this directory with Python 3.13 and Lean 4.37.1 on PATH.

    python mle.py -2 0 1 4 9 --tol 1e-9 --out Example.lean
    lean Example.lean

Choose a fresh output filename per run. Decimal inputs are exact rationals. For negative fractions or negative scientific notation put -- after all options and before the data. The exact answers are m and s in the generated theorem. Console decimals are rounded. The tolerance e is absolute in the units of the data.

The Python search is untrusted. Lean checks the exact rational inequality or frequency classification in each standalone file by kernel reduction. Inspect the data and arguments in the theorem to confirm the input. The following mathematical implication is a hand proof, not formalized in Lean. This is a small-sample prototype. Search, precision or checker resource limits can prevent an answer.

## Why the certificate works

Minimize the negative log likelihood up to constants
F(M,S) = sum log(((M-x)^2+S^2)/S), S > 0.

At the proposed (m,s), set d=m-x and u=(2sd,s²-d²)/(s²+d²) for each observation. Each u is a unit vector. Write g=sum u, A=sum uuᵀ, H=nI-A. Both matrices are positive semidefinite with trace n and determinant D=det A. Hence the smallest eigenvalue of H is at least D/n.

For any unit direction w=(p,q) and r≥0, set
B=cosh r-q sinh r, M=m+s p sinh r/B, S=s/B.
These rays cover the upper half-plane. In reverse, cosh r=1+((M-m)²+(S-s)²)/(2sS), p sinh r=(M-m)/S and q sinh r=cosh r-s/S.

Substitution gives F(M,S)-F(m,s)=sum log(cosh r + a sinh r), a=u·w.
With t=tanh r the radial derivative is

    sum (a+t)/(1+at)
    = g·w + sum t(1-a²)/(1+at)
    ≥ -‖g‖ + t/(1+t) D/n.

Lean checks D>0 and ‖g‖ < e D/(2(s+e)n), with s,e positive.
For r≥log(1+e/s), t/(1+t)=(1-exp(-2r))/2 ≥ e/(2(s+e)).
Thus the derivative is uniformly positive outside this radius. A minimum exists by compactness of the closed parameter disk, and lies strictly inside. At fixed r the points form a circle centered at (m,s cosh r) of radius s sinh r. Their Euclidean distance to (m,s) is at most s(exp(r)-1), proving error < e.

Uniqueness follows by starting the same rays at any minimum. The second derivative is the sum of (1-a²)/(cosh r+a sinh r)², strictly positive since the certificate implies at least three distinct observations by the boundary analysis below. Three distinct observations give three distinct unit vectors at every base point, so not all are parallel.

## Boundary cases

If k observations equal x, setting M=x and sending S to zero makes the likelihood proportional asymptotically to S^(n-2k). A strict majority gives unbounded likelihood. For exactly half, pair each x with another observation y. The identity

    ((M-x)²+S²)((M-y)²+S²) = S²(x-y)² + ((M-x)(M-y)+S²)²

gives the sharp upper bound for each pair, approached simultaneously in that limit. Equality requires (M-x)(M-y)+S²=0 for every pair. This is a semicircle when all y coincide and impossible otherwise. These cases cannot pass the regular certificate: it implies existence with every minimizer inside a compact subset of S>0, whereas the semicircle approaches S=0.
