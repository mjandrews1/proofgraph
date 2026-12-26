#!/usr/bin/env python3
"""mg-live census (P8) v4 - the provenance-scoped count.

v3's PMID_ filter still counted 1.07M works: the COCI walk wrote ~1.05M
work STUBS into the same namespace. The honest oracle is what only the
pubmed_loader writes: ^record("pubmed",wid) - one provenance node per
loaded corpus work. Counts are scoped to exactly those wids, so both
sides of the P8 table count "what the pubmed loader wrote", not what
the store accumulated since (MARC works and citation-graph stubs stay
out). Fail-loud: no catch-alls.
"""
import glob
import os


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
os.environ["ydb_dist"] = d
os.environ["ydb_gbldir"] = "/var/lib/yottadb/ols/ils.gld"
os.environ["ydb_routines"] = "%s %s/utf8 ." % (d, d)

import yottadb  # noqa: E402


def subs(key):
    return list(key.subscripts)


pubmed = yottadb.Key("^record")["pubmed"]
wlist = subs(pubmed)
print("DIAG corpus size (provenance nodes): %d, first: %r"
      % (len(wlist), wlist[:3]))
if not wlist:
    raise SystemExit("no ^record(pubmed) nodes: wrong store?")

work = yottadb.Key("^entity")["work"]
mesh = yottadb.Key("^meshEdge")
abstract_wids = set(subs(yottadb.Key("^entity")["abstract"]))

works = len(wlist)
authors = edges = qualedges = abstracts = 0
for w in wlist:
    authors += len(subs(work[w]["author"]))
    for dui in subs(mesh[w]):
        for ver in subs(mesh[w][dui]):
            edges += 1                    # the bare (wid,dui,ver) edge
            qualedges += len(subs(mesh[w][dui][ver]))  # depth-4 leaves
    if w in abstract_wids:
        abstracts += 1

print("works=%d authors=%d mesh_edges=%d qual_edges=%d abstracts=%d"
      % (works, authors, edges, qualedges, abstracts))
