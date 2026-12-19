"""Gamma shape and rate with a standalone Lean certificate."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from pathlib import Path
import argparse, subprocess, shutil, tempfile

HERE = Path(__file__).resolve().parent

def dec(x):
    return D(x.numerator)/D(x.denominator)

def gap(a):
    y = a+20
    t = 1/(y*y)
    h = 1/(2*y)+t*(D(1)/12+t*(-D(1)/120+t*(D(1)/252+t*(-D(1)/240+t*(D(1)/132-t*691/32760)))))
    return (a/y).ln() + sum(1/(a+i) for i in range(20)) + h

def fit(xs, digits):
    if not xs or min(xs)<=0 or not 0<=digits<=14:
        raise ValueError("Use positive observations and 0 to 14 digits")
    if len(set(xs))==1:
        return None
    m = sum(xs,F(0))/len(xs)
    with localcontext() as ctx:
        ctx.prec = 65
        d = sum(dec(m/x).ln() for x in xs)/len(xs)
        if d<=0:
            raise ArithmeticError("Insufficient precision for nearly constant sample")
        l, r = D(0), 2/d
        for _ in range(220):
            a = (l+r)/2
            if gap(a)>d:
                l = a
            else:
                r = a
        unit = F(1,10**(digits+2))
        def bounds(x):
            k = round(x/unit)
            return max(x/2 if k < 50 else unit,(k-49)*unit), (k+49)*unit
        lo,hi = bounds(F(a)) if m>=1 else (m*z for z in bounds(F(a)/m))
        return lo,hi,lo/m,hi/m,100*unit

def rat(z):
    return f"({z.numerator} / {z.denominator} : Rat)"

def certificate(xs, result):
    data = "[" + ", ".join(map(rat,xs)) + "]"
    if result is None:
        goal = f"({data} : List Rat) = List.replicate {len(xs)} {rat(xs[0])} ∧ 0 < {rat(xs[0])}"
    else:
        goal = "GammaMLE.check " + data + " " + " ".join(map(rat,result)) + " = true"
    return (HERE/"Check.lean").read_text(encoding="utf8") + "\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\ntheorem sample_certificate :\n  " + goal + " := by decide +kernel\n"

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
    parser.add_argument("--digits",type=int,default=10)
    parser.add_argument("--out",type=Path,default=Path("Result.lean"))
    opt = parser.parse_args()
    result = fit(opt.xs,opt.digits)
    source = certificate(opt.xs,result)
    verify(source)
    with opt.out.open("x",encoding="utf8") as out:
        out.write(source)
    print("Lean checked:",opt.out)
    if result is None:
        print("Constant sample. No finite MLE.")
    else:
        for name,(a,b) in zip(["shape","rate"],[result[:2],result[2:4]]):
            print(name, "approximately", dec((a+b)/2), "exact interval", a,b)

