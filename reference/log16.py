"""Generate bounded half-input log tables at build time. No network needed."""
from pathlib import Path
from ieee import FORMATS
from gamma32 import arb,ctx
from hashlib import sha256
import sys
f=FORMATS[16]
def generate(prec):
    with ctx.workprec(prec):
        for complement,stop in [(False,0x7c00),(True,0x3c00)]:
            for k in range(1,stop):
                x=arb(f.decode(k))
                t=(12-((1-x) if complement else x).log())*(1<<112)
                v=t.floor().unique_fmpz()
                if v is None or not 0<=int(v)<1<<117: raise ArithmeticError(k)
                yield int(v)

if __name__=='__main__':
    values=list(generate(224))
    if '--verify' in sys.argv and values!=list(generate(384)):
        raise ArithmeticError('table mismatch')
    digest=sha256(b''.join(v.to_bytes(16,'little') for v in values)).hexdigest()
    print('log entries',len(values),'SHA256',digest)
    target=Path(__file__).resolve().parents[1]/'build/half_logs.h'
    target.parent.mkdir(exist_ok=True)
    with target.open('w',encoding='ascii') as out:
        print('static const log_pair half_logs[] = {',file=out)
        for v in values: print('{0x%xULL,0x%xULL},'%(v&((1<<64)-1),v>>64),file=out)
        print('};',file=out)
