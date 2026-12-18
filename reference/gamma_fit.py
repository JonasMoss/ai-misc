"""Gamma MLE from exact binary32 observations or exact (mean, gap) inputs.

A returned integer is the bit pattern of a round-to-nearest binary32.
No rounded intermediate statistic or fitted parameter feeds another result.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from gamma32 import INF, boundary, value, arb, ctx
from flint import fmpq

def exact(k):
    if type(k) is not int or not 0 < k < INF:
        raise ValueError("expected a positive finite binary32 bit pattern")
    return Fraction(value(k))

def ball(q):
    return arb(fmpq(q.numerator, q.denominator))

def locate(compare):
    """compare(mid, p) is positive iff the exact target exceeds mid."""
    low, high = 0, INF
    work = 0
    while low < high:
        j = (low + high)//2
        mid = Fraction(boundary(j))
        for p in (80, 128, 192, 320, 512, 768, 1280, 2048):
            with ctx.workprec(p):
                sign = compare(mid, p)
            work = max(work,p)
            if sign is not None:
                break
        else:
            raise ArithmeticError(f"unresolved rounding boundary above {j:#010x}")
        if sign == 0:
            return j+(j & 1), work
        if sign > 0:
            low = j+1
        else:
            high = j
    return low, work

def direction(x):
    if x > 0: return 1
    if x < 0: return -1
    return None

def parameters(m, gap):
    def compare(name, mid, p):
        threshold = {'shape':mid, 'rate':mid*m, 'scale':m/mid}[name]
        a = ball(threshold)
        diff = a.log()-a.digamma()-gap(p)
        return direction(-diff if name=='scale' else diff)
    return {name:locate(lambda b,p: compare(name,b,p))
            for name in ('shape','rate','scale')}

def from_summary(mean_bits, gap_bits):
    """Treat both supplied binary32 statistics as exact."""
    m,d = exact(mean_bits),exact(gap_bits)
    return parameters(m,lambda p: ball(d))

def from_sample(words):
    """Treat the supplied positive binary32 observations as exact."""
    counts = Counter(words)
    if not counts:
        raise ValueError("empty sample")
    n = counts.total()
    m = sum(exact(k)*count for k,count in counts.items())/n
    if len(counts)==1:
        raise ValueError("constant sample has no finite Gamma MLE")
    ratios = [(exact(k)/m,count) for k,count in counts.items()]

    @lru_cache(None)
    def gap(p):
        with ctx.workprec(p):
            total=arb(0)
            for r,count in ratios:
                t=ball(r-1)
                log_r = t.log1p() if abs(r-1)<=Fraction(1,2) else ball(r).log()
                total += count*(t-log_r)
            return total/n

    output = parameters(m,gap)
    output['mean'] = locate(lambda b,p: (m>b)-(m<b))
    output['gap'] = locate(lambda b,p: direction(gap(p)-ball(b)))
    return output

if __name__=='__main__':
    import sys
    words=[int(s,0) for s in sys.argv[1:]] or [0x3f800000,0x40000000,0x40400000]
    for name,(k,p) in from_sample(words).items():
        print(f'{name:6} {k:#010x} {value(k):.9g} ({p} bits)')
