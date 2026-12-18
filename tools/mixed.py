"""Mixed-precision raw fits. Use fit_words to preserve exact IEEE inputs."""
import ctypes as c
from pathlib import Path
import struct,sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'reference'))
from ieee import FORMATS

class Result(c.Structure):
    _fields_=[('bits',c.c_uint64*3),('nearest',c.c_uint),('precision',c.c_uint)]

run=c.CDLL(str(root/'build/mixed.dll')).cr_fit_mixed
run.argtypes=[c.c_uint,c.c_void_p,c.c_size_t,c.c_uint,c.c_uint,c.POINTER(Result)]
run.restype=c.c_int
names={'gamma':('shape','rate','scale'),'beta':('alpha','beta')}

def fit_words(model,words,src,dst):
    if model not in names or src not in FORMATS or dst not in FORMATS:
        raise ValueError('expected gamma or beta and widths 16, 32 or 64')
    words=tuple(words)
    if any(type(k)!=int or not 0<=k<1<<src for k in words):
        raise ValueError('bad IEEE word')
    raw=b''.join(k.to_bytes(src//8,'little') for k in words)
    r=Result()
    code=run(1 if model=='gamma' else 2,raw,len(words),src,dst,c.byref(r))
    if code==1: raise ValueError('invalid sample')
    if code==2: raise ValueError('constant sample')
    if code: raise ArithmeticError('unresolved at the precision cap')
    return tuple(r.bits[:len(names[model])]),r.nearest,r.precision

def fit(model,values,src,dst):
    words=[int.from_bytes(struct.pack('<'+FORMATS[src].code,x),'little') for x in values]
    bits,mask,p=fit_words(model,words,src,dst)
    return tuple(FORMATS[dst].decode(k) for k in bits),mask,p

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('model',choices=names)
    parser.add_argument('src',type=int,choices=FORMATS)
    parser.add_argument('dst',type=int,choices=FORMATS)
    parser.add_argument('values',nargs='+')
    parser.add_argument('--hex',action='store_true',help='inputs are IEEE bit patterns')
    a=parser.parse_args()
    words=[int(x,0) if a.hex else int.from_bytes(struct.pack('<'+FORMATS[a.src].code,float(x)),'little') for x in a.values]
    bits,mask,p=fit_words(a.model,words,a.src,a.dst)
    for i,(name,k) in enumerate(zip(names[a.model],bits)):
        print(name,FORMATS[a.dst].decode(k),f'0x{k:0{a.dst//4}x}','nearest' if mask&(1<<i) else 'faithful')
    print('MPFR precision',p)
