#!/usr/bin/env python3
"""pf_parse_fixture_test.py - rehearsal for the PF twin on a
purpose-built mini-MeSH fixture: a tiny corpus with KNOWN counts,
exercising every part of the capture contract before the 312MB real
run. Expected (hand-derived from the fixture below):
  descriptor=2 qualifier=2 adjacency=3 tree_leaves=3
  adjacency_dupes=1 qual_name_divergence=1
The fixture deliberately includes: a divergence case, a within-record
dupe, an entry-combination QualifierReferredTo OUTSIDE
AllowableQualifiersList (must be structurally excluded), and multiple
TreeNumbers per record."""
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "twin"))
from pf_parse_runner import load_desc, load_qual  # noqa: E402

QUAL = """<QualifierRecordSet>
<QualifierRecord><QualifierUI>Q000001</QualifierUI>
<QualifierName><String>drug therapy</String></QualifierName></QualifierRecord>
<QualifierRecord><QualifierUI>Q000002</QualifierUI>
<QualifierName><String>contraindications</String></QualifierName></QualifierRecord>
</QualifierRecordSet>
"""

DESC = """<DescriptorRecordSet>
<DescriptorRecord><DescriptorUI>D000001</DescriptorUI>
<DescriptorName><String>Drug &amp; Agent One</String></DescriptorName>
<TreeNumberList><TreeNumber>D01.001</TreeNumber>
<TreeNumber>D01.001.500</TreeNumber></TreeNumberList>
<AllowableQualifiersList>
<AllowableQualifier><QualifierReferredTo>
<QualifierUI>Q000001</QualifierUI>
<QualifierName><String>drug therapy</String></QualifierName>
</QualifierReferredTo></AllowableQualifier>
<AllowableQualifier><QualifierReferredTo>
<QualifierUI>Q000002</QualifierUI>
<QualifierName><String>contraindications</String></QualifierName>
</QualifierReferredTo></AllowableQualifier>
</AllowableQualifiersList>
</DescriptorRecord>
<DescriptorRecord><DescriptorUI>D000002</DescriptorUI>
<DescriptorName><String>Agent Two</String></DescriptorName>
<TreeNumberList><TreeNumber>D02.999</TreeNumber></TreeNumberList>
<AllowableQualifiersList>
<AllowableQualifier><QualifierReferredTo>
<QualifierUI>Q000001</QualifierUI>
<QualifierName><String>drug therapY</String></QualifierName>
</QualifierReferredTo></AllowableQualifier>
<AllowableQualifier><QualifierReferredTo>
<QualifierUI>Q000001</QualifierUI>
<QualifierName><String>drug therapy</String></QualifierName>
</QualifierReferredTo></AllowableQualifier>
</AllowableQualifiersList>
<Combination><QualifierReferredTo>
<QualifierUI>Q000002</QualifierUI>
<QualifierName><String>MUST NOT COUNT</String></QualifierName>
</QualifierReferredTo></Combination>
</DescriptorRecord>
</DescriptorRecordSet>
"""

EXPECT = (2, 3, 3, 1, 1)  # desc, adj, tree, dupes, diverge


def main():
    with tempfile.TemporaryDirectory() as d:
        q = Path(d) / "qual.xml"
        x = Path(d) / "desc.xml"
        q.write_text(QUAL)
        x.write_text(DESC)
        nqual, authority = load_qual(q)
        got = load_desc(x, authority)
        print(f"CENSUS descriptor={got[0]} qualifier={nqual} "
              f"adjacency={got[1]} tree_leaves={got[2]} "
              f"adjacency_dupes={got[3]} qual_name_divergence={got[4]}")
        if got != EXPECT or nqual != 2:
            print(f"PF FIXTURE TEST: RED - expected desc,adj,tree,dupes,"
                  f"diverge={EXPECT}, qual=2; got {got}, qual={nqual}")
            sys.exit(1)
        print("PF FIXTURE TEST: GREEN (scope gate excluded the "
              "combination block; divergence 1; dupe counted kept-once)")


if __name__ == "__main__":
    main()
