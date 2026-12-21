"""The Beta coordinate search alone (reference build), the forced faithful
answers of the tie build against whole Arb boxes, and the synthetic ties."""
from collections import Counter
import ctypes as c
import cr
from test_beta_c import cases, from_sample, value
from gamma32 import INF, ctx, arb


def verify(variant, samples):
    masks = Counter()
    for words in samples:
        got, mask, _ = cr.fit_words('beta', words, 32, 32, variant)
        expected, box = from_sample(words, box=True)
        masks[mask] += 1
        for i, k in enumerate(got):
            if mask & (1 << i):
                assert k == expected[i], (words, k, expected[i])
            else:
                # A distance of one float from RN alone is insufficient.
                # The whole Arb box must be between the strict neighbors.
                l, h = box[i]
                with ctx.workprec(640):
                    assert k <= INF and (not k or l > arb(value(k - 1)))
                    assert k + 1 >= INF or h < arb(value(k + 1))
    print(variant, dict(masks), flush=True)
    return masks


if __name__ == '__main__':
    assert verify('_reference', cases) == {3: len(cases)}
    assert verify('_ties', cases[:12]) == {0: 12}
    for model in ('gamma', 'beta'):
        assert c.CDLL(str(cr.BUILD / f'{model}_harness.dll')).test_last_pass() == 1
    print('reference search, forced faithful answers and synthetic exact ties passed')
