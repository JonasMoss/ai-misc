"""Differential test of the native fits against a reference that shares no code with MPFR or Arb.

The reference uses only Python's decimal and fractions modules: its own digamma and trigamma
(recurrence plus Bernoulli asymptotics), bisection for the Gamma shape, Newton for Beta, and
exact rational rounding to binary32. It is a high-precision approximation, not an interval
reference, so it refuses to decide any output whose exact value it cannot place clearly on one
side of a rounding midpoint (see REFUSE). That never happened in recorded runs.

Checks the raw-data binary32 rounded interfaces: fit.dll, fit_avx2.dll, beta.dll,
beta_avx2.dll and mixed.dll (32 to 32). A set nearest bit must match the reference exactly;
a clear bit must be within one encoding of it (faithful).

Usage from the repository root after the Windows builds:

    python tools/test_independent.py                 # seeds 1..3, 100 samples per model each
    python tools/test_independent.py 11 16 1500      # seeds 11..16, 1500 each (recorded run)
"""
import sys, struct, random
from pathlib import Path
from decimal import Decimal as D, getcontext
from fractions import Fraction as F

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fit as gfit, beta as bfit, mixed as mfit

PREC = 110        # decimal digits
REFUSE = 1e-40    # refuse to decide if the exact value is this close (in ulps) to a midpoint
getcontext().prec = PREC
TOL = D(10) ** -60   # relative Newton stopping tolerance for Beta


def bernoulli(N):
    A = [F(0)] * (N + 1); B = []
    for m in range(N + 1):
        A[m] = F(1, m + 1)
        for j in range(m, 0, -1): A[j - 1] = j * (A[j - 1] - A[j])
        B.append(A[0])
    return B

# Asymptotic series through B_74 at x >= 60: the first omitted term is below 1e-85.
BD = [D(b.numerator) / D(b.denominator) for b in bernoulli(80)]


def psi(x, shift=60):
    acc = D(0)
    while x < shift: acc -= 1 / x; x += 1
    s = x.ln() - 1 / (2 * x); x2 = x * x; p = x2
    for k in range(1, 38):
        s -= BD[2 * k] / (2 * k * p); p *= x2
    return s + acc


def psi1(x, shift=60):
    acc = D(0)
    while x < shift: acc += 1 / (x * x); x += 1
    s = 1 / x + 1 / (2 * x * x); p = x * x * x
    for k in range(1, 38):
        s += BD[2 * k] / p; p *= x * x
    return s + acc


def f32(b): return struct.unpack('<f', struct.pack('<I', b))[0]
def bits(x): return struct.unpack('<I', struct.pack('<f', x))[0]
def dec(f): return D(f.numerator) / D(f.denominator)


class Undecided(Exception):
    pass


def round32(v):
    """Round positive Decimal v to binary32, nearest even. Return (bits, margin in ulps)."""
    q = F(v)
    lo, hi = 0, 0x7f800000
    while hi - lo > 1:                     # largest encoding with value <= q
        mid = (lo + hi) // 2
        if F(f32(mid)) <= q: lo = mid
        else: hi = mid
    a = F(f32(lo))
    b = F(f32(lo + 1)) if lo + 1 < 0x7f800000 else F(2) ** 128
    m = (a + b) / 2
    margin = float(abs(q - m) / (b - a))
    if margin < REFUSE: raise Undecided(v)
    return (lo if q < m else lo + 1), margin


def gamma_ref(xs):
    fx = [F(x) for x in xs]; n = len(fx)
    md = dec(sum(fx) / n)
    d = -sum((dec(f) / md).ln() for f in fx) / n
    G = lambda a: a.ln() - psi(a)
    lo, hi = 1 / (2 * d), 1 / d            # the root lies strictly between these
    for _ in range(400):
        mid = (lo + hi) / 2
        if G(mid) > d: lo = mid
        else: hi = mid
        if hi - lo < lo * D(10) ** -(PREC - 25): break
    a = (lo + hi) / 2
    return [round32(a), round32(a / md), round32(md / a)]


def beta_ref(xs):
    fx = [F(x) for x in xs]; n = len(fx)
    L = sum(dec(f).ln() for f in fx) / n
    M = sum(dec(1 - f).ln() for f in fx) / n
    mu = sum(fx) / n; v = sum((f - mu) ** 2 for f in fx) / n
    c = mu * (1 - mu) / v - 1
    a, b = D(float(mu * c)), D(float((1 - mu) * c))
    if a <= 0 or b <= 0: a = b = D('0.5')
    for _ in range(400):
        s = a + b; ps = psi(s); t = psi1(s)
        Fa = ps - psi(a) + L; Hb = ps - psi(b) + M
        A = psi1(a) - t; B = psi1(b) - t; C = -t
        det = A * B - C * C
        da = (B * Fa - C * Hb) / det; db = (A * Hb - C * Fa) / det
        lam = D(1)
        while a + lam * da <= 0 or b + lam * db <= 0: lam /= 2
        a += lam * da; b += lam * db
        # Ill-conditioned samples stall near 1e-82 relative at 110 digits; 1e-60 is far
        # finer than REFUSE (about 1e-47 relative) and binary32 (about 6e-8).
        if abs(da) < a * TOL and abs(db) < b * TOL: break
    else:
        raise Undecided('Beta Newton did not converge')
    return [round32(a), round32(b)]


def gen_gamma(rng):
    kind = rng.randrange(7)
    n = rng.choice([2, 3, 5, 10, 50])
    if kind == 0: xs = [rng.gammavariate(rng.choice([0.1, 0.5, 2, 30]), 1) for _ in range(n)]
    elif kind == 1:                                   # adjacent floats
        base = bits(rng.uniform(0.5, 100)); xs = [f32(base + rng.randrange(4)) for _ in range(n)]
    elif kind == 2: xs = [2.0 ** rng.uniform(-140, 127) for _ in range(n)]
    elif kind == 3: xs = [f32(rng.randrange(1, 1 << 23)) for _ in range(n)]   # subnormals
    elif kind == 4: xs = [float(rng.randrange(1, 6)) for _ in range(n)]
    elif kind == 5: xs = [1.0] * (n - 1) + [rng.choice([2.0 ** 100, 2.0 ** -100, 1.0000001])]
    else: xs = [rng.lognormvariate(0, 3) for _ in range(n)]
    xs = [f32(bits(x)) for x in xs]
    xs = [x for x in xs if 0 < x < 3.4e38]
    return xs if len(xs) >= 2 and len(set(xs)) > 1 else None


def gen_beta(rng):
    kind = rng.randrange(6)
    n = rng.choice([2, 3, 5, 10, 40])
    if kind == 0: xs = [rng.betavariate(rng.choice([0.2, 1, 5]), rng.choice([0.3, 2, 40])) for _ in range(n)]
    elif kind == 1:
        base = bits(rng.uniform(0.01, 0.99)); xs = [f32(base + rng.randrange(4)) for _ in range(n)]
    elif kind == 2: xs = [1 - 2.0 ** -rng.randrange(1, 25) for _ in range(n)]
    elif kind == 3: xs = [2.0 ** -rng.uniform(1, 120) for _ in range(n)]
    elif kind == 4: xs = [rng.choice([0.25, 0.5, 0.75, 0.125]) for _ in range(n)]
    else: xs = [rng.choice([1e-30, 0.5, 1 - 2 ** -24]) for _ in range(n)]
    xs = [f32(bits(x)) for x in xs]
    xs = [x for x in xs if 0 < x < 1]
    return xs if len(xs) >= 2 and len(set(xs)) > 1 else None


def compare(tag, xs, ref, outs, stats):
    bad = 0
    for name, (got, mask) in outs.items():
        for k, (want, margin) in enumerate(ref):
            stats['margin'] = min(stats['margin'], margin)
            if mask & (1 << k):
                stats['nearest'] += 1
                if got[k] != want:
                    bad += 1; print(tag, 'NEAREST MISMATCH', name, k, xs, hex(got[k]), hex(want), margin)
            else:
                stats['faithful'] += 1
                if abs(got[k] - want) > 1:
                    bad += 1; print(tag, 'NOT FAITHFUL', name, k, xs, hex(got[k]), hex(want))
    return bad


def run(seed, count, stats):
    rng = random.Random(seed)
    bad = 0
    for _ in range(count):
        xs = gen_gamma(rng)
        if xs:
            ref = gamma_ref(xs)
            outs = {}
            r = gfit.fit(xs); outs['fit'] = ([bits(r.shape), bits(r.rate), bits(r.scale)], r.nearest)
            r = gfit.fit(xs, simd=True); outs['fit_avx2'] = ([bits(r.shape), bits(r.rate), bits(r.scale)], r.nearest)
            w, mask, _ = mfit.fit_words('gamma', [bits(x) for x in xs], 32, 32); outs['mixed'] = (list(w), mask)
            stats['gamma'] += 1
            bad += compare('GAMMA', xs, ref, outs, stats)
        xs = gen_beta(rng)
        if xs:
            ref = beta_ref(xs)
            outs = {}
            a, b, mask = bfit.fit_rounded(xs); outs['beta'] = ([bits(a), bits(b)], mask)
            a, b, mask = bfit.fit_rounded(xs, simd=True); outs['beta_avx2'] = ([bits(a), bits(b)], mask)
            w, mask, _ = mfit.fit_words('beta', [bits(x) for x in xs], 32, 32); outs['mixed'] = (list(w[:2]), mask)
            stats['beta'] += 1
            bad += compare('BETA', xs, ref, outs, stats)
    return bad


def main():
    first, last, count = (map(int, sys.argv[1:4]) if len(sys.argv) > 3 else (1, 3, 100))
    stats = {'gamma': 0, 'beta': 0, 'nearest': 0, 'faithful': 0, 'margin': 1.0}
    bad = sum(run(seed, count, stats) for seed in range(first, last + 1))
    print(f"seeds {first}..{last}: {stats['gamma']} Gamma and {stats['beta']} Beta samples, "
          f"{stats['nearest']} nearest and {stats['faithful']} faithful outputs checked, "
          f"closest midpoint margin {stats['margin']:.3g} ulp, failures {bad}")
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
