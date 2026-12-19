"""cr_gamma 32->32 against the Arb interval reference, the forced faithful
fallback against Arb signs, and invalid input."""
import random
import cr
from gamma_fit import from_sample, exact, ball
from gamma32 import INF, bits, value, ctx, arb

names = ('shape', 'rate', 'scale')


def check(words, force=False):
    expected = from_sample(words)
    got, mask, _ = cr.fit_words('gamma', words, 32, 32)
    assert mask == 7
    assert list(got) == [expected[k][0] for k in names], words
    if not force: return
    got, mask, _ = cr.fit_words('gamma', words, 32, 32, '_ties')
    assert mask == 0
    with ctx.workprec(640):
        m = ball(sum(map(exact, words)) / len(words))
        d = m.log() - sum(arb(value(k)).log() for k in words) / len(words)
        for name, k in zip(names, got):
            assert k % 2 == 0
            # Strictly inside the two floats surrounding the returned one.
            for j, side in ((k - 1, 1), (k + 1, -1)):
                if not 0 < j < INF: continue
                b = arb(value(j))
                a = b if name == 'shape' else b * m if name == 'rate' else m / b
                assert side * (-1 if name == 'scale' else 1) * (a.log() - a.digamma() - d) > 0


one = bits(1)
cases = [[one, bits(4)], [one, bits(2)], [one, one + 1], [1, 2], [1, INF - 1],
         [INF - 1, INF - 2], [one] * 255 + [one + 1], [1, 1, 2, 3], [1, 2, 3, 4, 5]]
for words in cases: check(words, True)
rng = random.Random(875)
for i in range(150):
    check([rng.randrange(1, INF) for _ in range(rng.randrange(2, 15))])
for data in [[], [0, 1], [-1, 2], [1, 1], [float('inf'), 1], [1, float('nan')]]:
    try: cr.fit('gamma', data)
    except ValueError: continue
    raise AssertionError(data)
print('159 comparisons, 9 forced fallback samples, 6 invalid cases passed')
