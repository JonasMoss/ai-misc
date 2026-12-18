# Raw Gamma fit timings

Windows x64, Core i7-12700, Zig 0.14.1, one thread, binary32 input arrays prebuilt in Python. Each time includes validation, all three estimates, rounding checks and ctypes dispatch. Array generation and Python conversion are excluded. The [baseline](results/fit-baseline.json) is the original DLL at 1f8518d. The [optimized results](results/fit-optimized.json) include output bytes for comparison. All 14 fixtures match byte for byte including the rounding flags.

| Gamma observations | Original | Optimized | Ratio |
|---:|---:|---:|---:|
| 2 | 3.126 ms | 1.00 µs | 3132× |
| 10 | 2.484 ms | 1.09 µs | 2275× |
| 100 | 3.680 ms | 1.64 µs | 2245× |
| 1,000 | 6.695 ms | 6.73 µs | 994× |
| 10,000 | 34.45 ms | 58.0 µs | 594× |
| 100,000 | 329.3 ms | 570 µs | 578× |
| 1,000,000 | 3.114 s | 5.63 ms | 553× |

These are repeated measurements of one deterministic Gamma(shape 2.5, scale 1.25) array per size. Medians of 7 batches or 3 for slow calls, after warmup. Ratios use unrounded medians. The smallest times are sensitive to call overhead.

At n=10,000, log-uniform data took 58.8 µs and a tight random cluster took 133 µs. Alternating 1 and the next float hit the MPFR path, taking 807 µs versus 34.05 ms originally. At n=10 this last case was slightly slower (674 versus 654 µs).

## Fresh datasets

[Latency run](results/fit-latency.json) times a single call on each independently generated sample. All nearest masks were 7. Slow calls affect the average. Timing alone does not identify which calls used MPFR.

| n | Samples | Median | Mean | p99 | Maximum |
|---:|---:|---:|---:|---:|---:|
| 10 | 5,000 | 1.2 µs | 14.1 µs | 3.5 µs | 3.75 ms |
| 1,000 | 2,000 | 7.1 µs | 18.2 µs | 15.6 µs | 5.75 ms |
| 10,000 | 500 | 58.6 µs | 60.2 µs | 90.7 µs | 213 µs |

## Reproduce

After the [Windows build](FIT.md), run from the repository root:

    python tools/test_fit_c.py
    python tools/test_fast.py
    python tools/bench_fit.py fit
    python tools/bench_fit.py mpfr_only
    python tools/bench_latency.py

The mpfr_only variant includes the new grouped log accumulator. To reproduce the historical baseline build 1f8518d in a separate checkout and copy its fit.dll to build/baseline.dll before running python tools/bench_fit.py baseline. The latency script updates the tracked latency file.
