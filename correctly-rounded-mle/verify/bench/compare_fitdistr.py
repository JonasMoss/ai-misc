"""MASS::fitdistr and stats::nlm on the ordinary samples of compare_uml.py, against the
Arb references: binary32 words wrong and relative errors of the doubles.
Needs R with MASS. Usage: python verify/bench/compare_fitdistr.py [Rscript]"""
import json, math, statistics, struct, subprocess, sys, tempfile
from pathlib import Path
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
import compare_uml as cu
from gamma32 import value

rscript = sys.argv[1] if len(sys.argv) > 1 else 'Rscript'
f32 = lambda w: struct.unpack('<f', struct.pack('<I', w))[0]


def word(v):
    if math.isnan(v): return None
    try: return struct.unpack('<I', struct.pack('<f', v))[0]
    except OverflowError: return 0x7f800000


samples = [('gamma', 'gamma', w) for w in cu.groups('gamma')['gamma']]
samples += [('beta', g, w) for g in ('beta', 'shapes') for w in cu.groups('beta')[g]]
with tempfile.TemporaryDirectory() as d:
    path = Path(d)/'in.txt'
    path.write_text(''.join(m + ' ' + ' '.join(value(x).hex() for x in w) + '\n' for m, _, w in samples))
    out = {k: subprocess.run([rscript, str(here/'fitdistr.R'), str(path), k], capture_output=True, text=True,
                             check=True).stdout.splitlines() for k in ('fitdistr', 'nlm')}
report = {}
for (m, g, w), line, k in [(s, l, k) for k in out for s, l in zip(samples, out[k])]:
    got = [float.fromhex(v) if v not in ('NaN', 'NA') else math.nan for v in line.split()]
    truth = cu.reference(m, w)[:2]
    t = report.setdefault(f'{k} {m}/{g}', dict(samples=0, failed=0, wrong=0, rel=[]))
    t['samples'] += 1
    if any(math.isnan(v) for v in got):
        t['failed'] += 1
        continue
    t['wrong'] += [word(v) for v in got] != truth
    t['rel'] += [abs(v / f32(e) - 1) for v, e in zip(got, truth)]
for k, t in report.items():
    rel = sorted(t.pop('rel'))
    t['median_rel'] = statistics.median(rel)
    t['p90_rel'] = rel[int(.9 * len(rel))]
    t['max_rel'] = rel[-1]
    print(k, t, flush=True)
(here.parent/'results'/'fitdistr.json').write_text(json.dumps(report, indent=2))
