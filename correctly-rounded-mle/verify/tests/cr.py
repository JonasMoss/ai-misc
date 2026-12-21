"""ctypes bindings for build/cr_shape, cr_gamma and cr_beta, and their test variants.

fit_words keeps exact IEEE inputs; fit packs Python floats first (rounding
them to the source format). Variants: '' product, '_avx2', '_reference'
(MPFR search only), '_ties' (forced faithful fallback)."""
import ctypes as c
import os
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / 'build'
sys.path.insert(0, str(ROOT / 'verify/reference'))
from ieee import FORMATS  # noqa: E402

OK, INVALID, CONSTANT, UNRESOLVED = range(4)
NAMES = {'gamma': ('shape', 'rate', 'scale'), 'beta': ('alpha', 'beta')}


class Result(c.Structure):
    _fields_ = [('bits', c.c_uint64 * 3), ('nearest', c.c_uint), ('precision', c.c_uint)]


def avx2():
    return os.name != 'nt' or bool(c.windll.kernel32.IsProcessorFeaturePresent(40))


_cache = {}


def load(model, variant=''):
    """The fit routine of build/cr_<model><variant>.dll."""
    key = (model, variant)
    if key not in _cache:
        if variant == '_avx2' and not avx2():
            raise RuntimeError('AVX2 is unavailable')
        fn = getattr(c.CDLL(str(BUILD / f'cr_{model}{variant}.dll')), f'cr_{model}_fit')
        fn.argtypes = [c.c_void_p, c.c_size_t, c.c_uint, c.c_uint, c.POINTER(Result)]
        fn.restype = c.c_int
        _cache[key] = fn
    return _cache[key]


def shape():
    """(cr_gamma_shape_f32, cr_gamma_shape_f16) from build/cr_shape.dll."""
    dll = c.CDLL(str(BUILD / 'cr_shape.dll'))
    f32, f16 = dll.cr_gamma_shape_f32, dll.cr_gamma_shape_f16
    f32.argtypes, f32.restype = [c.c_float], c.c_float
    f16.argtypes, f16.restype = [c.c_uint16], c.c_uint16
    return f32, f16


def pack(words, src):
    return b''.join(k.to_bytes(src // 8, 'little') for k in words)


def words_of(values, src):
    return [int.from_bytes(struct.pack('<' + FORMATS[src].code, x), 'little') for x in values]


def call(model, raw, n, src, dst, variant=''):
    """Raw status and Result, for tests of error handling."""
    r = Result()
    return load(model, variant)(raw, n, src, dst, c.byref(r)), r


def fit_words(model, words, src, dst, variant=''):
    """(bits, nearest mask, MPFR precision or 53)."""
    if model not in NAMES or src not in FORMATS or dst not in FORMATS:
        raise ValueError('expected gamma or beta and widths 16, 32 or 64')
    words = tuple(words)
    if any(type(k) != int or not 0 <= k < 1 << src for k in words):
        raise ValueError('bad IEEE word')
    code, r = call(model, pack(words, src), len(words), src, dst, variant)
    if code == INVALID: raise ValueError('invalid sample')
    if code == CONSTANT: raise ValueError('constant sample')
    if code: raise ArithmeticError('unresolved at the precision cap')
    return tuple(r.bits[:len(NAMES[model])]), r.nearest, r.precision


def fit(model, values, src=32, dst=32, variant=''):
    """(decoded estimates, nearest mask, precision)."""
    bits, mask, p = fit_words(model, words_of(values, src), src, dst, variant)
    return tuple(FORMATS[dst].decode(k) for k in bits), mask, p


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('model', choices=NAMES)
    parser.add_argument('src', type=int, choices=FORMATS)
    parser.add_argument('dst', type=int, choices=FORMATS)
    parser.add_argument('values', nargs='+')
    parser.add_argument('--hex', action='store_true', help='inputs are IEEE bit patterns')
    parser.add_argument('--variant', default='')
    a = parser.parse_args()
    words = [int(x, 0) for x in a.values] if a.hex else words_of(map(float, a.values), a.src)
    bits, mask, p = fit_words(a.model, words, a.src, a.dst, a.variant)
    for i, (name, k) in enumerate(zip(NAMES[a.model], bits)):
        print(name, FORMATS[a.dst].decode(k), f'0x{k:0{a.dst // 4}x}',
              'nearest' if mask & (1 << i) else 'faithful')
    print('precision', p)
