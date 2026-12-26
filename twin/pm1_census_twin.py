#!/usr/bin/env python3
"""pm1_census_twin.py - proofgraph Q5: an INDEPENDENT implementation
of the census instrument's rule (data/census_mglive.py v4, read from
source this session), for the guest-side differential.

Independence is structural, not cosmetic: the instrument is
CORPUS-DRIVEN (iterate the provenance nodes, reach into per-work
subtrees); the twin is STORE-DRIVEN (walk each store global whole,
KEEP only what the corpus scope admits). Two opposite traversal
orders over the same rule - if they ever disagree, one of the two has
a bug, and the disagreement is the finding, never a tie-break.

The rule (from the instrument, verbatim semantics):
  - corpus = ^record("pubmed") subscripts (the pubmed_loader's
    provenance nodes; NOT a PMID_ prefix filter - v4's correction)
  - works   = |corpus|
  - authors = SUM over corpus wids of |^entity("work",w,"author")|
    subscripts - PAIRS, not distinct authors
  - mesh_edges   = (w,dui,ver) triples with w in corpus
  - qual_edges   = depth-4 leaves under those triples
  - abstracts    = |abstract_wids INTERSECT corpus|

Standing ledger facts honored: the yottadb PYTHON BINDING path (never
the MUMPS CLI until the EQUAL wall is understood); subscripts are a
PROPERTY not a method (fail loud, no catch-alls); the fail-loud posture
throughout.

Usage: pm1_census_twin.py            (prints the same CENSUS line)
"""
import glob
import os
import sys

# The P8 snapshot (Dec 22 2026) is the ANCHOR, not a static pin: the
# store is LIVE and grows with the engine's refresh cadence (the Q5
# run itself observed +20 works / +144 authors / +147 mesh_edges /
# +124 quals over the snapshot, abstracts EXACT). The VERDICT is the
# DIFFERENTIAL: this census vs the instrument's simultaneous census,
# compared in jobs/q5_run.sh. A standalone run prints deltas vs the
# anchor informationally and never claims RED for live growth.
P8 = {"works": 26217, "authors": 132767, "mesh_edges": 215123,
      "abstracts": 17925}


def resolve_ydb_dist():
    candidates = (sorted(glob.glob("/usr/local/lib/yottadb/*"), reverse=True)
                  + sorted(glob.glob("/usr/lib/yottadb/*"), reverse=True)
                  + ["/opt/yottadb/current"])
    for d in candidates:
        if os.path.isfile(os.path.join(d, "ydb")) and os.path.isfile(
                os.path.join(d, "mumps")):
            return d
    return None


d = resolve_ydb_dist()
if d is None:
    raise SystemExit("no yottadb dist found")
os.environ["ydb_dist"] = d
os.environ["ydb_gbldir"] = "/var/lib/yottadb/ols/ils.gld"
os.environ["ydb_routines"] = "%s %s/utf8 ." % (d, d)

import yottadb  # noqa: E402


def subs(key):
    # Property, not a method (the ledger's v1 catch-all lesson).
    out = list(key.subscripts)
    return out


corpus = set(subs(yottadb.Key("^record")["pubmed"]))
if not corpus:
    raise SystemExit("no ^record(pubmed) nodes: wrong store?")

# STORE-DRIVEN walks, filtered by the corpus scope:
authors = 0
for w in subs(yottadb.Key("^entity")["work"]):
    if w in corpus:   # out-of-scope works (MARC, COCI stubs) stay out
        authors += len(subs(yottadb.Key("^entity")["work"][w]["author"]))

edges = 0
qualedges = 0
mesh = yottadb.Key("^meshEdge")
for w in subs(mesh):
    if w not in corpus:
        continue
    for dui in subs(mesh[w]):
        for ver in subs(mesh[w][dui]):
            edges += 1
            qualedges += len(subs(mesh[w][dui][ver]))

abstract_wids = set(subs(yottadb.Key("^entity")["abstract"]))
abstracts = len(abstract_wids & corpus)

works = len(corpus)
print("works=%d authors=%d mesh_edges=%d qual_edges=%d abstracts=%d"
      % (works, authors, edges, qualedges, abstracts))

# deltas vs the P8 anchor (informational; live growth is expected):
print("P8-anchor deltas: works=%+d authors=%+d mesh_edges=%+d "
      "abstracts=%+d (live store; abstracts expected EXACT)"
      % (works - P8["works"], authors - P8["authors"],
         edges - P8["mesh_edges"], abstracts - P8["abstracts"]))
# The verdict line is printed by jobs/q5_run.sh AFTER comparing the
# instrument's simultaneous census with this one.
