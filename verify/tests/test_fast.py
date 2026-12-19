"""Binary64 shortcuts (filter, binary64-output prediction) against the build
that decides by the directed MPFR search alone. Product and AVX2 builds, both
models, binary16 and binary32 data, every output width."""
import random
import cr
from ieee import FORMATS

rng = random.Random(159)
builds = ['', '_avx2'] if cr.avx2() else ['']
total = 0
passes = {}   # (model, deciding precision) of the product build


def compare(model, words, src, dst):
    global total
    want = cr.fit_words(model, words, src, dst, '_reference')
    for b in builds:
        got = cr.fit_words(model, words, src, dst, b)
        assert got[:2] == want[:2], (model, src, dst, b, words, got, want)
        if not b: passes[model, got[2]] = passes.get((model, got[2]), 0) + 1
    total += 1


def gamma_words(src, n):
    f = FORMATS[src]
    one, top = f.bias << f.fraction, (2 * f.bias + 1) << f.fraction
    e = rng.randrange(-f.bias + 4, f.bias - 4)
    kind = rng.randrange(4)
    if kind == 0: xs = [2. ** e * rng.gammavariate(2.5, 1) for _ in range(n)]
    elif kind == 1: xs = [2. ** e * (1 + rng.randrange(4096) * 2. ** -f.fraction) for _ in range(n)]
    elif kind == 2: return [rng.randrange(1, top) for _ in range(n)]
    else: xs = [2. ** e * (1 + 2. ** -f.fraction)] + [2. ** e] * (n - 1)
    return [k for k in cr.words_of(xs, src) if 0 < k < top] or [one, one + 1]


def beta_words(src, n):
    f = FORMATS[src]
    one = f.bias << f.fraction
    kind = rng.randrange(3)
    if kind == 0: xs = [rng.betavariate(rng.uniform(.3, 5), rng.uniform(.3, 5)) for _ in range(n)]
    elif kind == 1: return [rng.randrange(1, one) for _ in range(n)]
    else:
        base = rng.randrange(1, one - 64)
        return [base, base + 1] + [base + rng.randrange(64) for _ in range(n - 2)]
    return [k for k in cr.words_of(xs, src) if 0 < k < one] or [1, 2]


for src in (16, 32):
    for dst in (16, 32, 64):
        for i in range(40 if dst < 64 else 15):
            n = rng.choice([2, 3, 31, 32, 33, 64, 65, 128])
            for model, gen in (('gamma', gamma_words), ('beta', beta_words)):
                words = gen(src, n)
                if len(set(words)) > 1: compare(model, words, src, dst)
compare('gamma', cr.words_of([1 + i * 2 ** -23 for i in range(257)] * 2, 32), 32, 32)
# Every positive finite binary16 value, and every one below 1, as one sample.
for model, end in (('gamma', 0x7c00), ('beta', 0x3c00)):
    compare(model, list(range(1, end)), 16, 32)
print('product results by model and deciding precision:', dict(sorted(passes.items())))
print(total, 'shortcut vs MPFR-search comparisons passed for builds', builds)
