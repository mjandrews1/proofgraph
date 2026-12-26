#!/usr/bin/env python3
"""pc0_verify.py - proofgraph Q1(b): an INDEPENDENT implementation of
the PC-0 register chain verifier (the same rule the Dafny module
proves and register.rb implements): sha256 over the canonical JSON of
ts/type/payload/prev, GENESIS seed, recompute-verify.

Independent on purpose: no Ruby, no shared code with register.rb. If
the two verifiers ever disagree on a register, one of them has a bug -
that disagreement is the finding, not a tuning knob (prereg Q1(b)).

Fault injection: --tamper N rewrites the payload of entry N (a lie
committed into the chain). Both verifiers must catch it (hash
mismatch); this is the empirical face of the Integrity lemma.

Usage:
  pc0_verify.py <register.jsonl>              # verify, print [ok, n, status]
  pc0_verify.py <register.jsonl> --tamper 3   # verify a copy, entry 3 tampered
"""
import hashlib
import json
import sys
import tempfile
from pathlib import Path

GENESIS = "GENESIS"


def canonical(entry_no_hash):
    # Byte-identical to Ruby's JSON.generate on the parsed entry:
    # insertion order ts,type,payload,prev preserved, compact separators.
    return json.dumps(entry_no_hash, separators=(",", ":"))


def verify(path):
    p = Path(path)
    if not p.exists():
        return (False, 0, "absent")
    prev = GENESIS
    n = 0
    with p.open() as f:
        for line in f:
            e = json.loads(line)
            recorded = e.pop("hash", None)
            recomputed = hashlib.sha256(canonical(e).encode()).hexdigest()
            if recomputed != recorded:
                return (False, n, "hash mismatch")
            if e["prev"] != prev:
                return (False, n, "chain break")
            prev = recorded
            n += 1
    return (True, n, "ok")


def tamper_write(path, idx, out_path):
    """Copy the register, rewrite entry idx's payload (a committed lie),
    write the copy to out_path. The chain must catch the lie on verify
    (hash mismatch at idx at the latest)."""
    lines = Path(path).read_text().splitlines()
    if not 0 <= idx < len(lines):
        raise SystemExit(f"tamper index {idx} out of range (0..{len(lines)-1})")
    e = json.loads(lines[idx])
    e["payload"] = "TAMPERED-BY-FAULT-INJECTION"
    lines[idx] = json.dumps(e, separators=(",", ":"))
    Path(out_path).write_text("\n".join(lines) + "\n")


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    path = sys.argv[1]
    args = sys.argv[2:]
    if args and args[0] == "--tamper":
        idx = int(args[1])
        if len(args) >= 4 and args[2] == "--out":
            tamper_write(path, idx, args[3])
            print(f"twin tamper@{idx}: written {args[3]}")
        else:
            with tempfile.NamedTemporaryFile("w", suffix=".jsonl",
                                             delete=False) as f:
                tamper_write(path, idx, f.name)
                tmp = f.name
            result = verify(tmp)
            Path(tmp).unlink()
            print(f"twin tamper@{idx}: {list(result)}")
    else:
        result = verify(path)
        print(f"twin verify: {list(result)}")


if __name__ == "__main__":
    main()
