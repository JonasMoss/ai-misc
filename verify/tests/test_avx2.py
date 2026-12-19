"""AVX2 tails, alignment, subnormals and invalid lanes vs the MPFR search."""
import ctypes as c
import random
import cr

rng = random.Random(95)
cases = 0
for model, top in (('gamma', 0x7f800000), ('beta', 0x3f800000)):
    avx, ref = cr.load(model, '_avx2'), cr.load(model, '_reference')
    for n in (3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 95, 96, 97, 98, 99, 127, 128, 129, 191, 192, 193, 511, 1025):
        for offset in range(4):
            data = (c.c_uint32 * (n + offset))()
            for j in range(n):
                data[j + offset] = rng.choice([1, 0x007fffff, 0x00800000, top - 1, 0x3dbfffff,
                                               0x3dc00000, rng.randrange(1, top)])
            data[offset] = 1
            data[-1] = top - 1
            ptr = c.byref(data, offset * 4)
            a, b = cr.Result(), cr.Result()
            assert avx(ptr, n, 32, 32, c.byref(a)) == ref(ptr, n, 32, 32, c.byref(b)) == 0
            assert (a.bits[:], a.nearest) == (b.bits[:], b.nearest)
            for bad in (0, 0x80000000, 0x7f800000, 0x7fc00001, 0xbf800000) + ((0x3f800000,) if model == 'beta' else ()):
                data[-1] = bad
                assert avx(ptr, n, 32, 32, c.byref(a)) == cr.INVALID
            cases += 1
print(cases, 'alignment/tail comparisons and their invalid lanes passed')
