"""Single-thread timings of cr_gamma and cr_beta on fixed seeded samples.

    python verify/bench/bench.py [variant ...]     # e.g. '' _avx2 _reference
    python verify/bench/bench.py --latency         # one call per fresh sample

Packed inputs are prepared outside timing; times include validation, all
estimates, rounding checks and ctypes dispatch. Rows record output words,
nearest masks and the deciding precision, and every variant must agree on
words and masks. Writes verify/results/bench.json or latency.json."""
import ctypes as c, json, random, statistics, struct, sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tests'))
import cr
from cr import FORMATS

RESULTS = Path(__file__).resolve().parents[1] / 'results'


def sample(model, src, n, kind, seed=0):
    f = FORMATS[src]
    rng = random.Random(109 + n + seed)
    pack = lambda xs: b''.join(struct.pack('<' + f.code, x) for x in xs)
    one = f.bias << f.fraction
    if kind == 'ordinary':
        gen = (lambda: rng.gammavariate(2.5, 1.25)) if model == 'gamma' else (lambda: rng.betavariate(2, 5))
        return pack(gen() for _ in range(n))
    if kind == 'adjacent':   # two neighbouring values at one half: the MPFR path
        return cr.pack([one - (1 << f.fraction) + j % 2 for j in range(n)], src)
    if kind == 'cluster':    # 2,000 consecutive encodings just below one
        return cr.pack([one - 2000 + rng.randrange(2000) for _ in range(n)], src)
    if kind == 'wide':       # log-uniform over most of the exponent range
        hi = -1 if model == 'beta' else f.bias - 2
        return pack(2. ** rng.uniform(-f.bias + 2, hi) for _ in range(n))
    if kind == 'tiny':       # the two smallest positive encodings
        return cr.pack([1 + j % 2 for j in range(n)], src)
    raise ValueError(kind)


def fixtures():
    for m in ('gamma', 'beta'):
        for n in (2, 10, 100, 1000, 10000, 100000, 1000000):
            yield m, 32, 32, n, 'ordinary'
        for k in ('adjacent', 'cluster', 'wide'):
            for n in (10, 1000, 10000):
                yield m, 32, 32, n, k
        for s in (16, 32, 64):
            for d in (16, 32, 64):
                for n in (128, 100000):
                    if not (s == d == 32): yield m, s, d, n, 'ordinary'
        for s in (16, 32):
            yield m, s, 64, 1000, 'adjacent'
        yield m, 64, 64, 2, 'tiny'


def measure(fn, model, src, dst, n, kind, raw):
    r = cr.Result()
    args = (raw, n, src, dst, c.byref(r))
    def call():
        if fn(*args): raise ArithmeticError((model, src, dst, n, kind))
    t = time.perf_counter(); call(); warm = time.perf_counter() - t
    reps = max(1, min(10000, round(.012 / max(1e-6, warm))))
    times = []
    for _ in range(3 if warm > .08 else 7):
        t = time.perf_counter_ns()
        for _ in range(reps): call()
        times.append((time.perf_counter_ns() - t) / reps)
    return dict(model=model, src=src, dst=dst, n=n, kind=kind, median_ns=statistics.median(times),
                batches_ns=times, reps=reps, words=list(r.bits), mask=r.nearest, precision=r.precision)


def fixed(variants):
    rows = []
    for args in fixtures():
        raw = sample(args[0], args[1], args[3], args[4])
        for v in variants:
            row = dict(measure(cr.load(args[0], v), *args, raw), variant=v or 'product')
            rows.append(row)
            print(row['variant'], *args, f"{row['median_ns'] / 1000:.2f} us", row['mask'], row['precision'], flush=True)
        assert len({(tuple(r['words']), r['mask']) for r in rows[-len(variants):]}) == 1, args
        (RESULTS / 'bench.json').write_text(json.dumps(rows, indent=1))


def latency():
    rows = []
    for model in ('gamma', 'beta'):
        fn = cr.load(model)
        full = (1 << len(cr.NAMES[model])) - 1
        for n, count in [(10, 5000), (1000, 2000), (10000, 500)]:
            rng = random.Random(501 + n)
            gen = (lambda: rng.gammavariate(2.5, 1.25)) if model == 'gamma' else (lambda: rng.betavariate(2, 5))
            times = []
            for _ in range(count):
                raw = struct.pack(f'<{n}f', *(gen() for _ in range(n)))
                r = cr.Result()
                t = time.perf_counter_ns()
                code = fn(raw, n, 32, 32, c.byref(r))
                times.append(time.perf_counter_ns() - t)
                if code or r.nearest != full: raise ArithmeticError(model, n, code, r.nearest)
            times.sort()
            rows.append(dict(model=model, n=n, samples=count, median_ns=statistics.median(times),
                             mean_ns=statistics.mean(times), p99_ns=times[int(.99 * count) - 1], max_ns=times[-1]))
            print(rows[-1], flush=True)
    (RESULTS / 'latency.json').write_text(json.dumps(rows, indent=1))


if __name__ == '__main__':
    if '--latency' in sys.argv: latency()
    else: fixed(sys.argv[1:] or [''])
