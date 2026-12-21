"""Generate a compact exact-input binary16 Gamma shape lookup."""
from strict import _cell,arb,ctx,ball
from ieee import FORMATS
from pathlib import Path
import hashlib,struct
f=FORMATS[16]
out=bytearray()
with ctx.workprec(128):
    for k in range(1,f.inf):
        d=arb(f.decode(k))
        def residual(x): return x.log()-x.digamma()-d
        y=_cell(residual,f)
        if y is None: raise ArithmeticError(k)
        out.extend(struct.pack('<H',y))
with ctx.workprec(256):
    last=f.inf
    for k,(y,) in enumerate(struct.iter_unpack('<H',out),1):
        d=arb(f.decode(k))
        if not (0<y<=last and residual(ball(f.midpoint(y-1)))>0
                and (y==f.inf or residual(ball(f.midpoint(y)))<0)):
            raise ArithmeticError(k)
        last=y
path=Path(__file__).resolve().parents[1]/'results/shape16.bin'
path.write_bytes(out)
print(len(out)//2,'checked',len(out),'bytes',hashlib.sha256(out).hexdigest())
