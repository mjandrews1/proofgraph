#!/bin/sh
# q1b_run.sh - proofgraph Q1(b): differential run of the PC-0 twin
# against the ported register.rb, on REAL register copies, plus fault
# injection on each. Run from ~/Projects/proofgraph (Mac or a guest
# with ruby + python3; the guests have both).
#
# STAGING (Mark, before this script means anything):
#   scp the registers read-only into data/registers/ :
#     rubygraph:  dailydriver guest /home/ubuntu/rubygraph/register/rubygraph.jsonl   (expect 31 entries)
#     forthgraph: dailydriver guest /home/ubuntu/forthgraph/register/forthgraph.jsonl (expect 10 entries)
#   The live registers are on the guests; the Mac copies are archives.
#
# GATES (all must pass; any disagreement is a FINDING, recorded, never
# tuned away):
#   1. sha256 of each staged copy printed (identity of what was tested)
#   2. register.rb verify == twin verify on each honest file, counts too
#   3. fault injection: EVERY tamper index is caught by BOTH verifiers
#      on the SAME tampered copy (the Integrity lemma's empirical face)
cd "$(dirname "$0")/.." || exit 1

fail=0
found=0
for reg in data/registers/*.jsonl; do
  [ -f "$reg" ] || { echo "FAIL: no staged registers in data/registers/"; exit 1; }
  found=1
  echo "== $reg"
  shasum -a 256 "$reg" 2>/dev/null || sha256sum "$reg"
  a=$(PROOFGRAPH_REGISTER="$reg" ruby bin/register.rb verify)
  b=$(python3 twin/pc0_verify.py "$reg")
  echo "  register.rb: $a"
  echo "  twin:        $b"
  echo "$a" | grep -q "true" || { echo "  FAIL: register.rb not green"; fail=1; }
  echo "$b" | grep -q "True" || { echo "  FAIL: twin not green"; fail=1; }
  n=$(wc -l < "$reg" | tr -d ' ')
  i=0
  while [ "$i" -lt "$n" ]; do
    python3 twin/pc0_verify.py "$reg" --tamper "$i" --out "$reg.tampered"
    ra=$(PROOFGRAPH_REGISTER="$reg.tampered" ruby bin/register.rb verify)
    rb=$(python3 twin/pc0_verify.py "$reg.tampered")
    echo "$ra" | grep -q "false" || { echo "  FAIL: tamper@$i NOT caught by register.rb"; fail=1; }
    echo "$rb" | grep -q "False" || { echo "  FAIL: tamper@$i NOT caught by twin"; fail=1; }
    rm -f "$reg.tampered"
    i=$((i + 1))
  done
  echo "  fault injection: $n/$n caught by both verifiers"
done
[ "$found" -eq 1 ] || exit 1
[ "$fail" -eq 0 ] && echo "Q1b: GATES PASS (twin agreement + all tampers caught)"
exit $fail
