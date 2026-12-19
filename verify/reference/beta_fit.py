"""Arb reference for raw Beta data. Input is a sequence of binary32 encodings."""
from flint import acb
from gamma32 import arb,ctx,bits,value,boundary,INF

def score(a,b,u,v):
    t=(a+b).digamma()
    return t-a.digamma()-u,t-b.digamma()-v

def tri(x):
    return acb(x).polygamma(1).real

def inside(l,h,k):
    return (0<l and l<h and (k==0 or arb(boundary(k-1))<l)
            and (k==INF or h<arb(boundary(k))))

def from_sample(words, *, box=False):
    if not words or any(type(k)!=int or not 0<k<0x3f800000 for k in words):
        raise ValueError('expected encodings in (0,1)')
    if len(set(words))==1:
        raise ValueError('constant sample')
    with ctx.workprec(640):
        xs=[arb(value(k)) for k in words]
        n=len(xs)
        u=-sum(x.log() for x in xs)/n
        v=-sum((-x).log1p() for x in xs)/n
        m=sum(xs)/n
        variance=sum((x-m)**2 for x in xs)/n
        k=m*(1-m)/variance-1
        a,b=[max((p*k).mid(),arb(1)/1024) for p in (m,1-m)]
        for _ in range(120):
            x,y=score(a,b,u,v)
            A,B,C=tri(a),tri(b),tri(a+b)
            det=A*B-C*(A+B)
            if not det>0: break
            if abs(x)<arb(2)**-410 and abs(y)<arb(2)**-410:
                ka,kb=bits(float(a)),bits(float(b))
                # Inverse information applied to a small positive vector.
                f=arb(2)**-400/det
                da,db=f*B,f*A
                l,r,h,s=[t.mid() for t in (a-da,b-db,a+da,b+db)]
                if (inside(l,h,ka) and inside(r,s,kb)
                        and all(t>0 for t in score(l,r,u,v))
                        and all(t<0 for t in score(h,s,u,v))):
                    if box: return (ka,kb), ((l,h),(r,s))
                    return ka,kb
            da=((B-C)*x+C*y)/det
            db=(C*x+(A-C)*y)/det
            for _ in range(160):
                if a+da>0 and b+db>0: break
                da/=2
                db/=2
            else: break
            a,b=(a+da).mid(),(b+db).mid()
    raise ArithmeticError('Arb could not certify Beta result')
