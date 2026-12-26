#!/usr/bin/env python3
"""pc0_selftest.py - rehearsal for the PC-0 twin: build a synthetic
5-entry register with the SAME hash rule (sha256 over canonical JSON
of ts/type/payload/prev, GENESIS seed), verify it green, then tamper
EVERY index and require every tamper to be caught. This is a harness
rehearsal, NOT a verdict: Q1(b)'s verdict needs the REAL registers."""
import hashlib
import json
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "twin"))
from pc0_verify import canonical, tamper_write, verify  # noqa: E402

failures = []


def build_register(path, n=5):
    prev = "GENESIS"
    with open(path, "w") as f:
        for i in range(n):
            e = {"ts": f"2026-12-26T00:0{i}:00Z",
                 "type": "run" if i % 2 else "prereg",
                 "payload": {"entry": i}}
            e["prev"] = prev
            h = hashlib.sha256(canonical(e).encode()).hexdigest()
            rec = dict(e)
            rec["hash"] = h
            f.write(json.dumps(rec, separators=(",", ":")) + "\n")
            prev = h


def main():
    with tempfile.TemporaryDirectory() as d:
        reg = Path(d) / "synthetic.jsonl"
        build_register(reg)
        ok, n, status = verify(reg)
        print(f"honest register: [{ok}, {n}, {status!r}]")
        if (ok, n, status) != (True, 5, "ok"):
            failures.append("honest register not green")
        for i in range(5):
            tampered = Path(d) / f"tamper{i}.jsonl"
            tamper_write(reg, i, tampered)
            tok, tn, tstatus = verify(tampered)
            print(f"tamper@{i}: [{tok}, {tn}, {tstatus!r}]")
            if tok:
                failures.append(f"tamper@{i} NOT caught")
        # A chain break (not a hash lie): swap two entries' order.
        lines = reg.read_text().splitlines()
        broken = Path(d) / "broken.jsonl"
        broken.write_text("\n".join([lines[1], lines[0]] + lines[2:]) + "\n")
        bok, bn, bstatus = verify(broken)
        print(f"reorder: [{bok}, {bn}, {bstatus!r}]")
        if bok:
            failures.append("reorder NOT caught")
    if failures:
        print("PC0 SELFTEST: RED")
        for f in failures:
            print("  " + f)
        sys.exit(1)
    print("PC0 SELFTEST: GREEN (5-entry chain verified; 5/5 tamper "
          "caught; reorder caught)")


if __name__ == "__main__":
    main()
