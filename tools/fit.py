"""ctypes binding. Inputs are converted to binary32 before fitting."""
import ctypes as c
import os
from pathlib import Path

class Result(c.Structure):
    _fields_=[('shape',c.c_float),('rate',c.c_float),('scale',c.c_float),('nearest',c.c_uint)]

def load(name='fit'):
    if name=='fit_avx2' and os.name=='nt' and not c.windll.kernel32.IsProcessorFeaturePresent(40):
        raise RuntimeError('AVX2 is unavailable')
    dll=c.CDLL(str(Path(__file__).resolve().parents[1]/'build'/(name+'.dll')))
    routine=dll.cr_gamma_fit_f32
    routine.argtypes=[c.POINTER(c.c_float),c.c_size_t,c.POINTER(Result)]
    routine.restype=c.c_int
    return routine

_run=load()
_vector=None

def fit(xs, *, simd=False):
    global _vector
    if simd and _vector is None:
        _vector=load('fit_avx2')
    run=_vector if simd else _run
    data=(c.c_float*len(xs))(*xs)
    result=Result()
    code=run(data,len(xs),c.byref(result))
    if code==1: raise ValueError('expected positive finite binary32 data')
    if code==2: raise ValueError('constant sample has no finite Gamma MLE')
    if code: raise ArithmeticError('internal enclosure check failed')
    return result

if __name__=='__main__':
    import sys
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--simd',action='store_true')
    parser.add_argument('values',nargs='*',type=float)
    args=parser.parse_args()
    r=fit(args.values or [1,4],simd=args.simd)
    for i,name in enumerate(('shape','rate','scale')):
        print(name,format(getattr(r,name),'.9g'),
              'correctly rounded' if r.nearest & (1<<i) else 'faithful')
