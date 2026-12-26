#!/bin/sh
# pf23_run.sh - proofgraph Q3(b)/Q4(b): the independent Python twin of
# the loader's capture contract over the REAL staged MeSH 2026 bytes,
# gated against the four pins (31110/76/65360/633885), dupes 0,
# divergence 0. Run from ~/Projects/proofgraph (Mac; python3 only).
#
# STAGING: uses the rubygraph archive's pinned staged bytes (Mac):
#   ~/Projects/rubygraph/data/source/desc2026.gz  (sha256 ccd4d0d3... - the rubygraph register pin; printed here for the check)
#   ~/Projects/rubygraph/data/source/qual2026.xml (sha256 5b4ca9ca...)
# The gunzip is done HERE, from the pinned bytes, into /tmp - the
# twin never reads an unpinned artifact.
set -e
cd "$(dirname "$0")/.."

SRC="$HOME/Projects/rubygraph/data/source"
DESC_GZ="$SRC/desc2026.gz"
QUAL="$SRC/qual2026.xml"
[ -f "$DESC_GZ" ] || { echo "FAIL: $DESC_GZ missing"; exit 1; }
[ -f "$QUAL" ] || { echo "FAIL: $QUAL missing"; exit 1; }

echo "== staging identity (compare against the rubygraph register: ccd4d0d3... / 5b4ca9ca...)"
shasum -a 256 "$DESC_GZ" "$QUAL"

echo "== gunzip from the pinned bytes"
DESC_XML=/tmp/proofgraph-desc2026.xml
gunzip -c "$DESC_GZ" > "$DESC_XML"
shasum -a 256 "$DESC_XML"

echo "== the twin run (independent parser, same capture contract)"
python3 twin/pf_parse_runner.py "$QUAL" "$DESC_XML"
rm -f "$DESC_XML"
echo "Q3/Q4 twin: run complete; the RECONCILE line above is the verdict"
