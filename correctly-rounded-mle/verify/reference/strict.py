"""Nearest-only reference from exact binary32 words. See ROUNDING.md.
No cap by default: a true halfway case can run forever. Use max_bits for testing.
"""
from fractions import Fraction
from gamma32 import arb, ctx
from ieee import FORMATS
from gamma_fit import ball

def _cell(sign,fmt):
    lo,hi=0,fmt.inf
    while lo<hi:
        j=(lo+hi)//2
        # A binary64 midpoint may need 54 bits or an exponent outside binary64.
        s=sign(ball(fmt.midpoint(j)))
        if s>0: lo=j+1
        elif s<0: hi=j
        else: return None
    return lo

def _beta(x,L,M,p):
    # At fixed x find a y where both score signs agree.
    px=x.digamma()
    low,high=arb(2)**-1077,arb(2)**2101
    y=x
    for i in range(p+16):
        py=y.digamma()
        t=(x+y).digamma()
        f=t-px+L
        g=t-py+M
        if f>0 and g>0: return 1
        if f<0 and g<0: return -1
        if f<g: low=y
        elif g<f: high=y
        else: return 0
        y=((low*high).sqrt() if i<13 else (low+high)/2).mid()
        if not low<y<high: return 0
    return 0

def nearest(words,model,*,input_bits=32,output_bits=32,max_bits=None):
    """Return (bit patterns, precision) in shape/rate/scale or alpha/beta order."""
    fmt=FORMATS[output_bits]
    xs=[FORMATS[input_bits].exact(k) for k in words]
    if model not in ('gamma','beta') or (model=='beta' and any(x>=1 for x in xs)):
        raise ValueError('unknown model or invalid Beta observation')
    if len(set(xs))<2:
        raise ValueError('empty or constant sample')
    n=len(xs)
    mean=sum(xs,Fraction(0))/n
    p=128
    while max_bits is None or p<=max_bits:
        with ctx.workprec(p):
            L=sum(ball(x).log() for x in xs)/n
            if model=='gamma':
                m=ball(mean)
                d=m.log()-L
                def residual(a):
                    return a.log()-a.digamma()-d
                result=(_cell(residual,fmt),_cell(lambda r:residual(r*m),fmt),
                        _cell(lambda s:-residual(m/s),fmt))
            else:
                M=sum(ball(1-x).log() for x in xs)/n
                result=(_cell(lambda a:_beta(a,L,M,p),fmt),_cell(lambda b:_beta(b,M,L,p),fmt))
            if None not in result: return result,p
        p*=2
    raise ArithmeticError('no strict decision before the requested precision limit')
