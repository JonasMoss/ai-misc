"""cr_beta 32->32 against the Arb Beta reference, symmetry, and errors."""
import random
import cr
from gamma32 import bits, value
from beta_fit import from_sample

rng = random.Random(182)
cases = [[1, 2], [1, 0x3f7fffff], [0x3f7ffffe, 0x3f7fffff], [bits(.5), bits(.5) + 1],
         [bits(.125), bits(.25), bits(.5), bits(.75)], [bits(.25), bits(.75)]]
for i in range(24):
    n = [2, 5, 16, 32][i % 4]
    cases.append([bits(rng.uniform(.0001, .9999)) for _ in range(n)])
    cases.append([rng.randrange(1, 0x3f800000) for _ in range(n)])
    base = rng.randrange(1, 0x3f7ff000)
    cases.append([base, base + 1] + [base + rng.randrange(16) for _ in range(n - 2)])


def fit(xs):
    got, mask, _ = cr.fit('beta', xs)
    assert mask == 3, xs
    return got


def check_samples():
    for words in cases:
        actual, mask, _ = cr.fit_words('beta', words, 32, 32)
        expected = from_sample(words)
        assert mask == 3 and actual == expected, (words, actual, expected)


if __name__ == '__main__':
    check_samples()
    xs = [.125, .25, .5, .75]
    assert fit(xs) == fit([1 - x for x in xs])[::-1] == fit(xs[::-1])
    for data, status in [([], 1), ([0, .5], 1), ([1, .5], 1), ([float('nan'), .5], 1), ([.5], 2), ([.25, .25], 2)]:
        raw = cr.pack(cr.words_of(data, 32), 32) or b'\0'
        code, r = cr.call('beta', raw, len(data), 32, 32)
        assert code == status and r.bits[:] == [0, 0, 0] and r.nearest == 0
    for src, dst in [(8, 32), (32, 8), (128, 32)]:
        assert cr.call('beta', b'\0' * 16, 1, src, dst)[0] == cr.INVALID
    print(len(cases), 'Arb matches, reflection, reversal and 9 error tests passed')
