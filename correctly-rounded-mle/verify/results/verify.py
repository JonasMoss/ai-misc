"""Check archived chunk accounting, without recomputing special functions."""
from pathlib import Path
from collections import Counter
import json

root = Path(__file__).resolve().parent
summary = json.loads((root / "status.json").read_bytes())
rows = [json.loads(line) for line in (root / "chunks.jsonl").read_bytes().splitlines()]
rows.append(json.loads((root.parent / "reference/scan-3f800000-3f900000.jsonl").read_bytes()))
cursor = (76 << 23) + 1
counts = Counter()
for row in sorted(rows, key=lambda r: r["start"]):
    n = row["stop"] - cursor
    if (row["start"] != cursor or n <= 0 or sum(row["counts"].values()) != n
            or any(type(v) is not int or v < 0 for v in row["counts"].values())
            or row.get("hard")):
        raise ValueError(f"Bad chunk or unexpected hard case at {cursor:#x}")
    counts.update(row["counts"])
    cursor = row["stop"]
if (cursor != 185 << 23 or counts != {"80": 882570206, "128": 31788065}
        or dict(counts) != summary["counts"] or summary["state"] != "complete"
        or counts.total() != summary["checked"] or summary["total"] != counts.total()):
    raise ValueError("Summary mismatch")
print(f"{len(rows):,} ranges, {counts.total():,} consecutive inputs, counts match")
