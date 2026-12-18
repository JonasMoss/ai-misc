"""Experimental two-corner Beta MLE certificate. Positive negative-log means."""
from gamma32 import arb, ctx, bits, value, boundary, INF
from flint import acb
import math

def score(a,b,u,v):
    t=(a+b).digamma()
    return t-a.digamma()-u,t-b.digamma()-v

def tri(x):
    return acb(x).polygamma(1).real

def certify(u,v,box,ka,kb):
    l,m,h,n=box
    for low,high,k in [(l,h,ka),(m,n,kb)]:
        if not 0<k<INF or not (0<low and arb(boundary(k-1))<low and low<high and high<arb(boundary(k))):
            return False
    return all(t>0 for t in score(l,m,u,v)) and all(t<0 for t in score(h,n,u,v))

def solve_beta(u,v):
    if any(not math.isfinite(x) or x<=0 or value(bits(x))!=x for x in (u,v)):
        raise ValueError("Expected exact positive finite binary32 statistics")
    with ctx.workprec(160):
        u,v=arb(u),arb(v)
        if (-u).exp()+(-v).exp()>=1:
            raise ValueError("Outside the open mean domain")
        a=b=arb(1)
        for _ in range(100):
            x,y=score(a,b,u,v)
            A,B,C=tri(a),tri(b),tri(a+b)
            det=A*B-C*(A+B)
            if not det>0: break
            if abs(x)<arb(2)**-100 and abs(y)<arb(2)**-100:
                ka,kb=bits(float(a)),bits(float(b))
                for j in (48,72,96):
                    f=arb(2)**(-j)/det
                    da,db=f*B,f*A
                    box=tuple(t.mid() for t in (a-da,b-db,a+da,b+db))
                    if certify(u,v,box,ka,kb):
                        return value(ka),value(kb)
                break
            da=((B-C)*x+C*y)/det
            db=(C*x+(A-C)*y)/det
            for _ in range(160):
                if a+da>0 and b+db>0: break
                da/=2
                db/=2
            else: break
            a,b=(a+da).mid(),(b+db).mid()
    raise ArithmeticError("Unresolved; no certified answer")

if __name__=='__main__':
    for u,v in [(1,1),(1.5,.5),(.5,1.5),(.75,.75),(2,1),(3,.25),(.7,.7)]:
        u,v=value(bits(u)),value(bits(v))
        print(u,v,solve_beta(u,v))
