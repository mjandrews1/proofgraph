#!/bin/sh
# rehearse_twins.sh - the three twin rehearsals (harness self-tests on
# synthetic data and fixtures). NOT verdicts: verdicts need the real
# registers (q1b_run.sh) and the real staged bytes (pf23_run.sh), plus
# Dafny verification (Mac, brew install dafny).
# GREEN, in-sandbox, Dec 26 2026 (recorded in the knowledge file).
cd "$(dirname "$0")/.." || exit 1
python3 tests/pc0_selftest.py || exit 1
python3 tests/pf1_selftest.py || exit 1
python3 tests/pf_parse_fixture_test.py || exit 1
echo "TWIN REHEARSALS: ALL GREEN"
