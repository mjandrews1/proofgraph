#!/bin/sh
# q5_run.sh - proofgraph Q5: the PM-1 twin differential, guest-side
# (the store lives on the ils guest of the container host; the
# yottadb binding exists only there). Mark stages both files into
# the guest, runs instrument and twin back to back, and pastes the
# two census lines back. The DIFFERENTIAL is the verdict: two opposite
# traversal orders over the same rule must print the same numbers.
#
# The four EXACT pins (P8): 26,217 / 132,767 / 215,123 / 17,925;
# qual_edges within the recorded +3 refresh wedge (130,868-130,871).
#
# Mark runs this FROM THE MAC (the staging is the manual part):
#   scp data/census_mglive.py container:/tmp/
#   scp twin/pm1_census_twin.py container:/tmp/
#   ssh container "lxc file push /tmp/census_mglive.py /tmp/pm1_census_twin.py ils/root/"
#   ssh container "lxc exec ils -- bash -lc 'cd /root && python3 census_mglive.py && echo ---- && python3 pm1_census_twin.py'"
# Expect: two IDENTICAL census lines, both within the pins/wedge.
echo "Q5 is a GUEST-SIDE run - follow the staging sequence in this file's"
echo "comments; paste BOTH census lines back for the verdict entry."
