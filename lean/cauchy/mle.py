"""Joint Cauchy MLE. Run python mle.py -2 0 1 4 9 --tol 1e-9"""
from collections import Counter
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
import argparse, subprocess, shutil, tempfile

HERE = Path(__file__).resolve().parent

def fit(xs, tol):
    if not xs or tol <= 0:
        raise ValueError("Need observations and positive tolerance")
    n = len(xs)
    x, k = Counter(xs).most_common(1)[0]
    if 2*k > n:
        return 1, x
    if 2*k == n:
        return (2 if len(set(xs)) == 2 else 3), x
    with localcontext() as ctx:
        ctx.prec = 50 + max(len(str(abs(z.numerator))) + len(str(z.denominator))
                            for z in [*xs, tol])*2
        def dec(z):
            return D(z.numerator)/D(z.denominator)
        data = sorted(map(dec, xs))
        m = data[n//2]
        s = sorted(abs(x-m) for x in data)[n//2]
        def objective(u, v):
            return sum((((u-x)**2+v*v)/v).ln() for x in data)
        for _ in range(300):
            a = b = c = g = h = D(0)
            for x in data:
                d = m-x
                r = s*s+d*d
                u, v = 2*d*s/r, (s*s-d*d)/r
                a += v*v
                b -= u*v
                c += u*u
                g += u
                h += v
            det = a*c-b*b
            if det <= 0:
                raise ArithmeticError("Insufficient precision")
            e = dec(tol)
            if (g*g+h*h).sqrt() < e*det/(4*(s+e)*n):
                unit = min(tol,F(s))*F(det)/(100*n*n)
                grid = 10**max(0,len(str(unit.denominator))-len(str(unit.numerator))+2)
                return 0, F(round(F(m)*grid),grid), F(round(F(s)*grid),grid)
            p, q = (b*h-c*g)/det, (b*g-a*h)/det
            step = min(D(1), D(1)/max(D(1), 2*abs(p), 2*abs(q)))
            old = objective(m,s)
            for _ in range(180):
                u, v = m+step*s*p, s*(1+step*q)
                if objective(u,v) <= old + step*(p*g+q*h)/4:
                    m,s = u,v
                    break
                step /= 2
            else:
                raise ArithmeticError("Line search failed")
    raise ArithmeticError("No certificate within iteration limit")

def rat(z):
    return f"({z.numerator} / {z.denominator} : Rat)"

def certificate(xs, result, tol):
    data = "[" + ", ".join(map(rat,xs)) + "]"
    code, *args = result
    if code:
        prop = f"Cauchy.classify {data} {rat(args[0])} = {code}"
    else:
        prop = f"Cauchy.check {data} " + " ".join(map(rat,[*args,tol])) + " = true"
    return (HERE/"Check.lean").read_text(encoding="utf8") + "\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\ntheorem sample_certificate :\n  " + prop + " := by decide +kernel\n"

def verify(source):
    local = HERE.parent/"lean-4.37.1-windows/bin/lean.exe"
    lean = str(local) if local.exists() else shutil.which("lean")
    if not lean:
        raise RuntimeError("Lean 4 required on PATH")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"Test.lean"
        path.write_text(source, encoding="utf8")
        subprocess.run([lean,str(path)],check=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("xs",nargs="+",type=F)
    parser.add_argument("--tol",type=F,default=F(1,10**8))
    parser.add_argument("--out",type=Path,default=Path("Result.lean"))
    opt = parser.parse_args()
    result = fit(opt.xs,opt.tol)
    source = certificate(opt.xs,result,opt.tol)
    verify(source)
    with opt.out.open("x",encoding="utf8") as out:
        out.write(source)
    print("Lean checked:",opt.out)
    code,x,*rest = result
    if code == 0:
        print("location =", D(x.numerator)/D(x.denominator))
        print("scale    =", D(rest[0].numerator)/D(rest[0].denominator))
        print("Absolute tolerance per parameter for exact fractions in file:",opt.tol)
    elif code == 1:
        print("Unbounded likelihood at location",x,"as scale tends to zero")
    elif code == 2:
        y = next(z for z in opt.xs if z != x)
        print("All positive-scale points on semicircle with center", (x+y)/2, "radius", abs(x-y)/2)
    else:
        print("No maximizer. Finite supremum approached at",x,"as scale tends to zero")


