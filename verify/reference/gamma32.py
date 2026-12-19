"""Inverse of log(x)-digamma(x), positive finite binary32 -> binary32."""
import sys, math, struct
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'vendor'))
from flint import arb, ctx

INF = 0x7f800000
SMALL = (127-51)<<23
LARGE = (127+58)<<23

def value(k):
    return struct.unpack('>f',struct.pack('>I',k))[0]

def bits(x):
    try:
        return struct.unpack('>I',struct.pack('>f',x))[0]
    except OverflowError:
        return INF

def boundary(k):
    """Exact midpoint immediately above k, including overflow."""
    return (value(k)+(value(k+1) if k+1<INF else 2.**128))/2

def reciprocal(k, half):
    # Integer round-to-nearest, including subnormal and overflow.
    n,d=value(k).as_integer_ratio()
    if half: n*=2
    e=d.bit_length()-n.bit_length()
    if (d<<max(0,-e)) < (n<<max(e,0)): e-=1
    e=max(-126,e)
    if e>127: return INF
    q,r=divmod(d<<max(0,23-e),n<<max(0,e-23))
    den=n<<max(0,e-23)
    q+=int(2*r>den or (2*r==den and q%2))
    return ((e+126)<<23)+q

def guess(d):
    lo,hi=0.5/d,1/d
    for _ in range(29):
        x=(lo+hi)/2
        y=x
        corr=0.
        while y<12:
            corr+=1/y
            y+=1
        t=1/(y*y)
        g=0.5/y+t*(1/12+t*(-1/120+t*(1/252+t*(-1/240+t/132))))
        if x<12: g+=math.log(x/y)+corr
        if g>d: lo=x
        else: hi=x
    return bits((lo+hi)/2)

def compare(k,d):
    # Sign of G(boundary(k))-d equals sign of exact root minus boundary.
    x=boundary(k)
    for p in (80,128,192,320,640,1280):
        with ctx.workprec(p):
            a=arb(x)
            diff=a.log()-a.digamma()-arb(d)
            if diff>0: return 1,p
            if diff<0: return -1,p
    raise ArithmeticError(f"Unresolved midpoint for d={d.hex()}, k={k:#x}")

def solve(k,force=False):
    if not 0<k<INF: raise ValueError("Expected positive finite binary32")
    if not force and (k<=SMALL or k>=LARGE):
        return reciprocal(k,k<=SMALL),0
    d=value(k)
    i=guess(d)
    lo,hi=0,INF
    prec=0
    while lo<hi:
        if i>lo:
            sign,p=compare(i-1,d)
            prec=max(prec,p)
            if sign<0:
                hi=i-1
                i=(lo+hi)//2
                continue
        if i<hi:
            sign,p=compare(i,d)
            prec=max(prec,p)
            if sign>0:
                lo=i+1
                i=(lo+hi)//2
                continue
        return i,prec
    return lo,prec

if __name__=='__main__':
    for s in sys.argv[1:] or ['0x00000001','0x3f800000','0x7f7fffff']:
        k=int(s,0)
        y,p=solve(k)
        print(f'{k:#010x} ({value(k):.9g}) -> {y:#010x} ({value(y):.9g})',p or 'reciprocal')
