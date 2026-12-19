# Binary32 Gamma shape reference

Given exact positive finite binary32 d, round the unique positive solution of
G(x) = log(x) - digamma(x) = d to nearest binary32, ties to even.
This excludes computation of d from data. No rate, NaN, signed zero or negative input handling. Output may overflow to positive infinity.

Python 3.13 on Windows with python-flint 0.9.0 installed from requirements.txt.
On another machine install python-flint==0.9.0 via pip.

    python gamma32.py 0x3f800000 0x7f7fffff
    python test32.py
    python scan.py 0x3f900000 0x3fa00000

Arguments are raw bits. Scan ranges are half open and logs are exclusive-create. Only a final summary means a scan completed. Check unresolved counts separately. Use one process per range, not threads (shared precision context).

## Midpoint test

G is strictly decreasing since the trigamma sum exceeds its integral 1/x.
A binary64 approximation guesses a bin. The two boundaries are exact binary64 midpoints, using 2^128 as the successor at overflow. FLINT Arb evaluates G at these points with increasing precision. Strict opposite signs certify the bin. A wrong guess leads to a bracketed binary search. If even 1280 bits cannot resolve a sign, raise an error, never assume a tie. There is no all-input termination proof. See https://flintlib.org/doc/arb.html and https://dlmf.nist.gov/5.9 .

## Why reciprocal rounding works in the tails (hand proof)

Binet's integral gives 1/(2x) < G(x) < 1/(2x)+1/(12x²).
Also G(x)<1/x by the recurrence and ψ(x+1)>log x (integrate log against the Gamma(x+1,1) density and use strict Jensen on the reciprocal). Therefore the solution is strictly between 1/(2d) and 1/d.

* For d ≤ 2^-51 put r=1/(2d). Substituting r+1 in the upper bound gives G(r+1)<d. Thus x-r<1 and (x-r)/r<2^-50.
* For d ≥ 2^58 put r=1/d. By recurrence G(x)=1/x+log x-ψ(1+x), and ψ(1+x)<ψ(2)<1. Since x>1/(2d), (r-x)/r < (log(2d)+1)/d < 2^-50 (the bound decreases with d).

Neither interval can include any rounding boundary. Write r=2^k/M with positive integer M<2^24. Every positive binary32 midpoint including the overflow threshold is B=N·2^j with odd 1<N<2^25. The first midpoint at zero is far below r (r>2^-128). If j>k then B≥3·2^(k+1)>2r. Otherwise B-r=2^j(NM-2^(k-j))/M, and NM is not a power of two because N>1 is odd, so |B-r|≥2^j/M. Hence |B-r|/r≥2^(j-k)=B/(NMr)≥1/(2NM)>2^-50 whenever B≥r/2, since NM<2^49. Boundaries with B<r/2 are farther than r/2. So every boundary is more than 2^-50 r from r, while the solution is closer. The code rounds r using integer division and remainder.

The argument covers 1,224,736,768 inputs analytically. The remaining 914,358,271 were scanned (see ../results). This is a numerical reference relying on Arb and the implementation, not a Lean proof. Tests recheck sampled outputs using the same Arb library at 320 bits.

