"""ctypes binding. Inputs are converted to binary32 before fitting."""
import ctypes as c
from pathlib import Path

class Result(c.Structure):
    _fields_=[('shape',c.c_float),('rate',c.c_float),('scale',c.c_float),('nearest',c.c_uint)]

def load(name='fit'):
    dll=c.CDLL(str(Path(__file__).resolve().parents[1]/'build'/(name+'.dll')))
    routine=dll.cr_gamma_fit_f32
    routine.argtypes=[c.POINTER(c.c_float),c.c_size_t,c.POINTER(Result)]
    routine.restype=c.c_int
    return routine

_run=load()

def fit(xs):
    data=(c.c_float*len(xs))(*xs)
    result=Result()
    code=_run(data,len(xs),c.byref(result))
    if code==1: raise ValueError('expected positive finite binary32 data')
    if code==2: raise ValueError('constant sample has no finite Gamma MLE')
    if code: raise ArithmeticError('internal enclosure check failed')
    return result

if __name__=='__main__':
    import sys
    r=fit(list(map(float,sys.argv[1:])) or [1,4])
    for i,name in enumerate(('shape','rate','scale')):
        print(name,format(getattr(r,name),'.9g'),
              'correctly rounded' if r.nearest & (1<<i) else 'faithful')
