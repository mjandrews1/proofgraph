#!/usr/bin/env python3
"""pf_parse_runner.py - proofgraph Q3/Q4: an INDEPENDENT Python
implementation of the forthgraph loader's CAPTURE CONTRACT (mesh_
loader.4th, modeled this session), run over the REAL staged MeSH 2026
bytes. Independent on purpose: it uses a standard tree-walking parser
(xml.etree.iterparse), NOT the hand-rolled byte recognizer - different
parser, same contract, same pins. That is the differential.

The contract (from mesh_loader.4th, read from source):
  - qual pass FIRST: QualifierRecord -> count + (QUI, TERM) authority
  - desc pass: DescriptorRecord -> count
  - AllowableQualifier-scoped qualifier capture (the v1.9 scope gate:
    QualifierReferredTo OUTSIDE AllowableQualifier is structurally
    excluded - entry-combination blocks)
  - counted kept-once dedupe within a record (expect 0)
  - qual_name_divergence gate vs the authority terms (expect 0)
  - TreeNumber leaves counted per record
  - pins: 31110 / 76 / 65360 / 633885

Usage: pf_parse_runner.py <qual2026.xml> <desc2026.xml>
Prints the CENSUS line in reconcile.4th's format.
"""
import sys
import xml.etree.ElementTree as ET

PINS = {
    "descriptor": 31110,
    "qualifier": 76,
    "tree_leaves": 65360,
    "adjacency": 633885,
}


def text_of(el):
    return "".join(el.itertext()) if el is not None else ""


def load_qual(path):
    """The qualifier authority table: QUI -> TERM."""
    authority = {}
    count = 0
    for _, rec in ET.iterparse(path, events=("end",)):
        if rec.tag == "QualifierRecord":
            count += 1
            qui = text_of(rec.find("QualifierUI"))
            term = text_of(rec.find("QualifierName/String"))
            if not qui:
                raise SystemExit("qualifier record without QualifierUI")
            authority[qui] = term
            rec.clear()
    return count, authority


def load_desc(path, authority):
    desc = 0
    adj = 0
    tree = 0
    dupes = 0
    diverge = 0
    for _, rec in ET.iterparse(path, events=("end",)):
        if rec.tag != "DescriptorRecord":
            continue
        desc += 1
        dui = text_of(rec.find("DescriptorUI"))
        if not dui:
            raise SystemExit("descriptor record closed without a DUI")
        for tn in rec.findall("./TreeNumberList/TreeNumber"):
            tree += 1
        # AllowableQualifier-scoped capture ONLY (the v1.9 scope gate:
        # QualifierReferredTo outside AllowableQualifier - the
        # entry-combination blocks - is structurally absent from this
        # path, same as IN.ALLOW in the Forth).
        slots = []
        # correction 66: the real MeSH container is AllowableQualifiersList
        # (plural Qualifiers; confirmed from rubygraph's loader source).
        # The wrong tag matched NOTHING -> adjacency=0 on the real run.
        for allow in rec.findall(
                "./AllowableQualifiersList/AllowableQualifier"):
            ref = allow.find("QualifierReferredTo")
            if ref is None:
                continue
            qui = text_of(ref.find("QualifierUI"))
            qname = text_of(ref.find("QualifierName/String"))
            if not qui:
                raise SystemExit("allowable qualifier without QualifierUI")
            slots.append((qui, qname))
        # counted kept-once dedupe within the record (expect 0),
        # divergence checked on KEPT slots only (WRITE.DESC's shape).
        seen = set()
        for qui, qname in slots:
            if qui in seen:
                dupes += 1
                continue
            seen.add(qui)
            adj += 1
            if qui in authority and authority[qui] != qname:
                diverge += 1
        rec.clear()
    return desc, adj, tree, dupes, diverge


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    qual_path, desc_path = sys.argv[1], sys.argv[2]
    nqual, authority = load_qual(qual_path)
    ndesc, nadj, ntree, dupes, diverge = load_desc(desc_path, authority)
    print(f"CENSUS descriptor={ndesc} qualifier={nqual} "
          f"adjacency={nadj} tree_leaves={ntree} "
          f"adjacency_dupes={dupes} qual_name_divergence={diverge}")
    green = (ndesc == PINS["descriptor"] and nqual == PINS["qualifier"]
             and ntree == PINS["tree_leaves"] and nadj == PINS["adjacency"]
             and dupes == 0 and diverge == 0)
    print("RECONCILE: " + ("GREEN (all four EXACT, dupes 0, divergence 0)"
                          if green else "RED - deltas above, listed, "
                          "not hand-waved"))
    sys.exit(0 if green else 1)


if __name__ == "__main__":
    main()
