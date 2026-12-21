"""univariateML 1.5.0 translated to C (with the Beta return fixed and the
tolerance tightened, see univariateml.c) against the certified fits: paired
timings and accuracy against the Arb references, binary32 to binary32.
Build the baseline with verify/bench/build_univariateml.ps1 first."""
import ctypes as c, json, random, statistics, sys, time
from pathlib import Path
here = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(here/'tests'), str(here/'reference')]
from cr import Result, load, BUILD
from gamma32 import bits, value
import gamma_fit, beta_fit
from test_beta_c import cases as beta_stress

dll = c.CDLL(str(BUILD/'univariateml.dll'))
repeat = dll.repeat_fit
repeat.argtypes = [c.c_void_p, c.c_void_p, c.c_size_t, c.POINTER(Result), c.c_size_t]
methods = {m: {'uml': getattr(dll, f'uml_{m}_fit'), 'cert': load(m), 'avx2': load(m, '_avx2')}
           for m in ('gamma', 'beta')}
width = {'gamma': 3, 'beta': 2}
full = {'gamma': 7, 'beta': 3}


def call(model, key, x, times=1):
    r = Result()
    if repeat(methods[model][key], x, len(x), c.byref(r), times):
        return None
    if key != 'uml' and r.nearest != full[model]:
        raise ArithmeticError('faithful only')
    return list(r.bits[:width[model]])


def floats(xs):
    return (c.c_float*len(xs))(*xs)


def timing(model):
    rows = []
    for n in (2, 10, 100, 1000, 10000, 100000, 1000000):
        rng = random.Random((2026 if model == 'gamma' else 192) + n)
        draw = (lambda: rng.gammavariate(2.5, 1.25)) if model == 'gamma' else (lambda: rng.betavariate(2, 5))
        x = floats([draw() for _ in range(n)])
        row = {'n': n}
        for k in methods[model]:
            start = time.perf_counter()
            got = call(model, k, x, 3)
            assert got is not None
            row[k] = dict(words=got, count=max(1, min(100000, round(.06/(time.perf_counter()-start)))), ns=[])
        order = list(methods[model])
        for i in range(12):
            for k in order[i % 3:] + order[:i % 3]:
                t = time.perf_counter_ns()
                got = call(model, k, x, row[k]['count'])
                row[k]['ns'].append((time.perf_counter_ns()-t)/row[k]['count'])
                assert got == row[k]['words']
        for k in order:
            row[k]['median'] = statistics.median(row[k]['ns'])
        rows.append(row)
        print(model, n, {k: round(row[k]['median'], 1) for k in order}, flush=True)
    return rows


def groups(model):
    rng = random.Random(672 if model == 'gamma' else 909)
    out = {}
    if model == 'gamma':
        for g in ('gamma', 'wide', 'tight', 'adjacent'):
            rows = []
            for i in range(200):
                n = [2, 5, 10, 32, 100][i % 5]
                if g == 'gamma': xs = [rng.gammavariate([.5, 2.5, 10, 100][i % 4], 1.25) for _ in range(n)]
                if g == 'wide': xs = [2**rng.uniform(-120, 120) for _ in range(n)]
                if g == 'tight': xs = [1+rng.randrange(2000)*2**-23 for _ in range(n)]
                if g == 'adjacent':
                    base = rng.randrange(1 << 23, 0x7f7ffffe)
                    xs = [value(base+(j % 2)) for j in range(n)]
                rows.append([bits(v) for v in floats(xs)])
            out[g] = rows
    else:
        out['beta'] = [[bits(rng.betavariate(2, 5)) for _ in range([4, 10, 32, 100][j % 4])] for j in range(120)]
        shapes = [(.5, .5), (.05, 3), (30, 2), (200, 300)]
        out['shapes'] = [[bits(rng.betavariate(*shapes[j % 4])) for _ in range([4, 10, 32, 100][j % 4])] for j in range(200)]
        out['shapes'] = [w for w in out['shapes'] if all(0 < v < 0x3f800000 for v in w) and len(set(w)) > 1]
        out['stress'] = beta_stress
    return out


def reference(model, words):
    if model == 'beta':
        return list(beta_fit.from_sample(words))
    ref = gamma_fit.from_sample(words)
    return [ref[k][0] for k in ('shape', 'rate', 'scale')]


def accuracy(model):
    result = {}
    for g, rows in groups(model).items():
        totals = {k: dict(failed=0, wrong=0, wrong_by=[0]*width[model], max_steps=0, example=None)
                  for k in methods[model]}
        for words in rows:
            truth = reference(model, words)
            x = floats([value(w) for w in words])
            for k, t in totals.items():
                got = call(model, k, x)
                if got is None:
                    t['failed'] += 1
                    continue
                if got != truth:
                    t['wrong'] += 1
                    t['example'] = t['example'] or dict(inputs=words, got=got, expected=truth)
                for j, (a, b) in enumerate(zip(got, truth)):
                    t['wrong_by'][j] += a != b
                    t['max_steps'] = max(t['max_steps'], abs(a-b))
        result[g] = dict(samples=len(rows), **totals)
        print(model, g, len(rows), {k: (t['failed'], t['wrong'], t['wrong_by'], t['max_steps'])
                                    for k, t in totals.items()}, flush=True)
    return result


if __name__ == '__main__':
    report = {m: dict(timings=timing(m), accuracy=accuracy(m)) for m in ('gamma', 'beta')}
    (here/'results'/'univariateml.json').write_text(json.dumps(report, indent=2))
