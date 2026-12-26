#!/bin/sh
# q5_run.sh - proofgraph Q5: the PM-1 twin differential, guest-side.
# The verdict is the DIFFERENTIAL: the instrument (corpus-driven) and
# the twin (store-driven) print the SAME census over the live store.
# The P8 numbers are the Dec-22 ANCHOR, not static pins (correction
# 75: the live store grows with the engine's refresh cadence).
#
# Guest-side invocation (the binding is the meshgraph-ils venv):
#   /opt/meshgraph-ils/.venv/bin/python3 census_mglive.py
#   /opt/meshgraph-ils/.venv/bin/python3 pm1_census_twin.py
# Compare the two census lines: identical => Q5 GREEN.
#
# The full staging sequence from the Mac:
#   scp data/census_mglive.py container:/tmp/
#   scp twin/pm1_census_twin.py container:/tmp/
#   ssh container "lxc file push /tmp/census_mglive.py /tmp/pm1_census_twin.py ils/root/"
#   ssh container "lxc exec ils -- bash -lc 'cd /root && I=/opt/meshgraph-ils/.venv/bin/python3; $I census_mglive.py | grep -v DIAG > /tmp/inst.txt; $I pm1_census_twin.py | grep works= > /tmp/twin.txt; diff /tmp/inst.txt /tmp/twin.txt && echo Q5 DIFFERENTIAL: GREEN (identical censuses, opposite traversals)'"
echo "Q5 is a GUEST-SIDE run - follow the staging sequence in this file's"
echo "comments; the diff of the two census lines is the verdict."
