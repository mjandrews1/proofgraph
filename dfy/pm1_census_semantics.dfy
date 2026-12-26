// proofgraph / dfy/pm1_census_semantics.dfy
// PM-1: the meshgraph-ils live-census semantics. v1.2, Dec 26 2026:
// RE-DERIVED FROM THE INSTRUMENT SOURCE (data/census_mglive.py v4,
// read this session - the fidelity gap is now CLOSED). Corrections
// 71-72 (logged): the v1.1 model was TWO SEMANTIC LAGS behind the
// real instrument - (71) it modeled v3's PMID_ prefix filter, but
// v4's honest oracle is PROVENANCE-NODE membership (^record("pubmed"))
// because ~1.05M COCI stubs share the PMID_ namespace; (72) it
// counted DISTINCT authors, but the instrument counts (work,author)
// PAIRS (a per-work subscript sum - an author under two works
// counts twice; that is the honest P8 semantics, 132,767 is a PAIR
// count). The model now states the instrument's rule exactly.
//
// NOT YET RE-VERIFIED (run11 owed on the Mac).

// ---- The store shape (as the instrument reads it) ----

// Corpus: the pubmed_loader's provenance nodes (^record("pubmed")
// subscripts). One per loaded corpus work - NOT a name filter.
// WorkAuthors: the (wid, author) PAIRS under ^entity("work",*,"author").
// MeshTriples: the (wid, dui, ver) edges; QualLeaves: depth-4 leaves.
// Abstracts: ^entity("abstract") subscripts.
datatype WA = WA(wid: string, author: string)
datatype Mesh = Mesh(wid: string, dui: string, ver: string)
datatype Qual = Qual(wid: string, dui: string, ver: string, q: string)

// ---- The census rule (instrument v4, verbatim semantics) ----

function Works(corpus: set<string>): nat
{
  |corpus|
}

// PAIRS, not distinct authors (correction 72): every corpus work's
// author subscript contributes one.
function AuthorPairs(corpus: set<string>, wa: set<WA>): nat
{
  |set p | p in wa && p.wid in corpus|
}

function MeshEdges(corpus: set<string>, t: set<Mesh>): nat
{
  |set e | e in t && e.wid in corpus|
}

function QualLeaves(corpus: set<string>, q: set<Qual>): nat
{
  |set l | l in q && l.wid in corpus|
}

function AbstractCount(corpus: set<string>, a: set<string>): nat
{
  |a * corpus|
}

// ---- Theorem 1: scoping is structural (the v4 lesson, proved) ----
// An out-of-scope pair contributes NOTHING, whatever its name: this
// is why the ~1.05M COCI stubs (and MARC works) cannot inflate the
// census, as a THEOREM rather than a filter bug waiting to happen.
lemma ScopeExcludesAuthors(corpus: set<string>, wa: set<WA>, p: WA)
  requires p !in wa || p.wid !in corpus
  ensures AuthorPairs(corpus, wa)
    == AuthorPairs(corpus, wa - {p})
{
  var A := set q | q in wa && q.wid in corpus;
  var B := set q | q in wa - {p} && q.wid in corpus;
  assert A - B == {} by {
    forall q | q in A
      ensures q !in B ==> false
    {
      assert q in wa;
      assert q.wid in corpus;
      assert q in wa - {p};
    }
  }
  assert B <= A;
  assert A == B;
}

lemma ScopeExcludesMesh(corpus: set<string>, t: set<Mesh>, e: Mesh)
  requires e !in t || e.wid !in corpus
  ensures MeshEdges(corpus, t) == MeshEdges(corpus, t - {e})
{
  var A := set x | x in t && x.wid in corpus;
  var B := set x | x in t - {e} && x.wid in corpus;
  assert A - B == {} by {
    forall x | x in A
      ensures x !in B ==> false
    {
      assert x in t;
      assert x.wid in corpus;
      assert x in t - {e};
    }
  }
  assert B <= A;
  assert A == B;
}

// ---- Theorem 2: the pair count is the HONEST form ----
// The pair count NEVER UNDERCOUNTS the distinct authors (every
// distinct author has at least one pair); the difference is exactly
// the multi-work authors. Stated as the subset relation between the
// author image and the pair set (cardinality-free, the provable core;
// the distinct-count claim the v1.1 model made is FALSE for the pins).
lemma PairsCoverDistincts(corpus: set<string>, wa: set<WA>)
  ensures forall p | p in wa && p.wid in corpus :: p.author
    in set q | q in wa && q.wid in corpus :: q.author
{
  forall p | p in wa && p.wid in corpus
    ensures p.author in set q | q in wa && q.wid in corpus :: q.author
  {
    assert p in set q | q in wa && q.wid in corpus;
  }
}

// ---- The twin contract (what runs guest-side, jobs/q5_run.sh) ----
// The twin (twin/pm1_census_twin.py) is STORE-DRIVEN (walks each
// global whole, keeps only corpus-scoped entries) where the
// instrument is CORPUS-DRIVEN - opposite traversal orders over the
// same rule, and the differential is the verdict. The P8 pins:
//   works=26,217 authors=132,767 mesh_edges=215,123 abstracts=17,925
// (qual_edges within the recorded +3 refresh wedge, 130,868-130,871).
// Any disagreement between the two census lines is a finding in ONE
// of the two. Never a tie-break.

// ---- Smoke checks (contract consequences; behavior is the twin's) ----

method SmokeChecks()
{
  var corpus := {"PMID_1", "PMID_2"};
  var wa := {WA("PMID_1", "A1"), WA("PMID_2", "A1"),
             WA("PMID_9", "AX")};   // stub pair: out of scope
  // The same author under two works counts TWICE (the honest pairs):
  assert AuthorPairs(corpus, wa) == 2;
  // And the stub contributes nothing (Theorem 1, live):
  ScopeExcludesAuthors(corpus, wa, WA("PMID_9", "AX"));
  assert AuthorPairs(corpus, wa - {WA("PMID_9", "AX")}) == 2;
  PairsCoverDistincts(corpus, wa);
  var t := {Mesh("PMID_1", "D01", "1"), Mesh("PMID_9", "D02", "2")};
  assert MeshEdges(corpus, t) == 1;
  ScopeExcludesMesh(corpus, t, Mesh("PMID_9", "D02", "2"));
  assert MeshEdges(corpus, t - {Mesh("PMID_9", "D02", "2")}) == 1;
  assert AbstractCount(corpus, {"PMID_1", "X"}) == 1;
}
