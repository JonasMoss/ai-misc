"""Product, AVX2 and MPFR-search builds agree with each other and with Arb
on aligned and misaligned binary32 data; then paired fresh-sample timings."""
import ctypes as c, json, random, statistics, time
import cr
from test_beta_c import cases, from_sample, bits

names = ['', '_avx2', '_reference'] if cr.avx2() else ['', '_reference']
fns = [cr.load('beta', v) for v in names]


def test(words, ref=True, offset=0):
    a = (c.c_uint32 * (len(words) + offset))(*([0] * offset + words))
    data = c.byref(a, offset * 4)
    times, outs = [], []
    for f in fns[:None if ref else -1]:
        r = cr.Result()
        t = time.perf_counter_ns()
        code = f(data, len(words), 32, 32, c.byref(r))
        times.append(time.perf_counter_ns() - t)
        assert code == 0 and r.nearest == 3
        outs.append(tuple(r.bits[:2]))
    assert len(set(outs)) == 1, outs
    if ref: assert outs[0] == from_sample(words), outs
    return times


for i, row in enumerate(cases):
    test(row, offset=i % 4)
rng = random.Random(909)
for i in range(120):
    n = [4, 5, 31, 32, 33, 95, 96, 97, 98, 99, 192, 193][i % 12]
    test([bits(rng.betavariate(2, 5)) for _ in range(n)], offset=i % 4)
print(len(cases) + 120, 'checks passed', flush=True)
results = {}
for n, count in [(10, 500), (1000, 300), (10000, 100)]:
    elapsed = [test([bits(rng.betavariate(2, 5)) for _ in range(n)], False) for _ in range(count)]
    results[n] = {name or 'product': dict(count=count, median_ns=statistics.median(col), mean_ns=statistics.mean(col),
                                          max_ns=max(col), over_1ms=sum(t > 1e6 for t in col))
                  for name, col in zip(names, zip(*elapsed))}
    print(n, {k: round(v['median_ns'] / 1000, 1) for k, v in results[n].items()}, 'us median', flush=True)
(cr.BUILD / 'beta_latency.json').write_text(json.dumps(results, indent=2))
