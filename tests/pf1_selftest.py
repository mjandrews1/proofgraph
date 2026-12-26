#!/usr/bin/env python3
"""pf1_selftest.py - rehearsal for the PF-1 twin: the model's own
smoke expectations, executed, plus the honest NUL-before-digit case
(v1.1's corrected termination contract) and the abort class."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "twin"))
from pf1_buf_to_n import buf_to_n  # noqa: E402

failures = []


def check(buf, expect_n, expect_ok, label):
    n, ok = buf_to_n(buf)
    print(f"{label}: (n={n}, ok={ok})")
    if (n, ok) != (expect_n, expect_ok):
        failures.append(f"{label}: expected ({expect_n}, {expect_ok})")


def main():
    pad = "x" * 250
    # v1.1 smoke 1: skip + parse, 256 bytes
    check("  123\x00" + pad, 123, True, "skip-and-parse")
    # v1.1 smoke 2: leading zeros
    check("007\x00" + "y" * 252, 7, True, "leading-zeros")
    # v1.1 smoke 3: no digit in the window -> loud abort
    check("abc\x00" + "z" * 252, 0, False, "no-digit-abort")
    # the corrected termination case: NUL BEFORE the digit (BUF>N
    # scans past NULs; the first-NUL witness would have been wrong)
    check("ab\x00" + "5" + "q" * 252, 5, True, "nul-before-digit")
    # digit run ends at the NUL
    check("998877\x00" + "x" * 249, 998877, True, "run-ends-at-nul")
    # contract violations must raise (the model's requires):
    try:
        buf_to_n("12" + "x" * 10)
        failures.append("short buffer accepted (contract hole)")
    except ValueError:
        print("short-buffer: refused (contract held)")
    try:
        buf_to_n("12" + "3" * 254)  # last byte is a digit
        failures.append("digit-last buffer accepted (contract hole)")
    except ValueError:
        print("digit-last: refused (contract held)")
    if failures:
        print("PF1 SELFTEST: RED")
        for f in failures:
            print("  " + f)
        sys.exit(1)
    print("PF1 SELFTEST: GREEN (parse, zeros, abort, nul-before-digit, "
          "both contract refusals)")


if __name__ == "__main__":
    main()
