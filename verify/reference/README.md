# Python references

Arb references and scans for the [Gamma](../../GAMMA.md) and [Beta](../../BETA.md) arguments, and the strict search of [ROUNDING.md](../../ROUNDING.md). Use Python 3.13 with python-flint 0.9.0 from requirements.txt. Arguments are raw IEEE encodings.

    python gamma32.py 0x3f800000 0x7f7fffff
    python test32.py
    python scan.py 0x3f900000 0x3fa00000

Scan ranges are half open and logs are exclusive-create. Only a final summary means a scan completed. Check unresolved counts separately. Use one process per range, not threads (shared precision context).
