#!/usr/bin/env python3
"""pf1_buf_to_n.py - proofgraph Q2: the Python twin of the PF-1 Dafny
model of forthgraph's BUF>N, translated function-by-function from
dfy/pf1_buf_to_n.dfy v1.1 (skip loop with the 255 loud guard, digit
loop, parse contract). The DIFFERENTIAL (Mark-side, later) runs this
against the real pForth word on the same inputs; tests/pf1_selftest.py
is the rehearsal (GREEN, in-sandbox, Dec 26 2026)."""
import sys


def buf_to_n(buf: str):
    """Returns (n, ok). ok=False models the loud ABORT (no digit in the
    guard window). Mirrors the model's contracts: |buf| >= 256
    (CBUF-size), non-digit last byte (termination)."""
    if len(buf) < 256:
        raise ValueError("model contract: |buf| >= 256 (CBUF-size)")
    if not buf or buf[-1].isdigit():
        raise ValueError("model contract: last byte non-digit")
    # --- skip loop (with the 255 loud guard) ---
    i = 0
    while i < 256 and not buf[i].isdigit():
        i += 1
    if i == 256:
        return (0, False)   # the loud ABORT path
    # --- digit loop ---
    n = 0
    while i < len(buf) and buf[i].isdigit():
        n = n * 10 + int(buf[i])
        i += 1
    return (n, True)


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    print(buf_to_n(sys.argv[1]))


if __name__ == "__main__":
    main()
