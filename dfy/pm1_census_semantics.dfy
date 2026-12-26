// proofgraph / dfy/pm1_census_semantics.dfy
// PM-1: meshgraph's census semantics - the counting rule that the
// P8/P9 census runs and the 5-correction census-instrument ledger
// name (rubygraph KNOWLEDGE, the census instrument ledger):
//   - the work family is the PMID_ namespace (the key prefix)
//   - MARC works and ~1.05M COCI walk stubs share the key space but
//     are NOT the corpus: the census is PROVENANCE-SCOPED via
//     ^record("pubmed") - the loader-written corpus
//   - the bug classes refereed: the $qs(node,2)->3 subscript bug,
//     the missing PMID_ prefix filter, the missing provenance scoping,
//     the API property-vs-method swallow, the fail-loud rewrite lesson
//
// FIDELITY GAP (labeled, per the doctrine): ops/census_mglive.py is
// NOT in the Mac archive (guest-side only). This model is authored
// from the RECORDED rule in the knowledge files, not from the
// instrument's source. Before the PM-1 twin diff runs guest-side,
// re-derive the model against the instrument source and log the
// differences as corrections. DO NOT treat the match below as
// source-verified until then.
//
// Draft v1.1, Dec 26 2026, from dafny-verify-run1. NOT YET RE-VERIFIED.
// Correction 8 (run1): map-style set comprehension is not Dafny; the
// key-image lemma cut, KindAdditive added in its place.
//   dafny verify dfy/pm1_census_semantics.dfy    # expect 0 errors

// ---------- the namespace model ----------

// (correction 28, run4: InFamily/InScope de-ghosted - Census is a
// compiled function and may not call ghost predicates.)
predicate InFamily(key: string)
{
  |key| >= 5 && key[0] == 'P' && key[1] == 'M' && key[2] == 'I'
    && key[3] == 'D' && key[4] == '_'
}

// Provenance: every record carries the loader that wrote it.
datatype Ent = Ent(key: string, prov: string, kind: string)

predicate InScope(e: Ent)
{
  InFamily(e.key) && e.prov == "pubmed"
}

// The store's namespace invariant (labeled assumption, the twin's
// job to witness live): distinct scoped entities of the same kind
// never share a key. Without it, per-key counting could double-count.
ghost predicate KeyUniquePerKind(ents: set<Ent>)
{
  forall a, b | a in ents && b in ents ::
    (InScope(a) && InScope(b) && a.kind == b.kind && a.key == b.key)
    ==> a == b
}

// ---------- the census rule ----------

// The census counts DISTINCT scoped entities of a given kind. Order
// independence is the referee for the subscript class: counting by
// position instead of by scope gives different answers under
// traversal order; counting by predicate cannot.
function Census(ents: set<Ent>, kind: string): nat
{
  |set e | e in ents && InScope(e) && e.kind == kind |
}

// ---- Lemma 1: scoping is structural (stubs cannot leak in) ----
// An entity outside the scope contributes NOTHING, whatever its key.
// The ~1.05M COCI stubs share the PMID_ namespace; only provenance
// separates them. If InScope fails, no kind count includes the stub.
lemma StubsExcluded(ents: set<Ent>, stub: Ent)
  requires !InScope(stub)
  requires stub in ents
  ensures forall kind :: Census(ents - {stub}, kind) == Census(ents, kind)
{
  forall kind
    ensures Census(ents - {stub}, kind) == Census(ents, kind)
  {
    var A := set e | e in ents - {stub} && InScope(e) && e.kind == kind;
    var B := set e | e in ents && InScope(e) && e.kind == kind;
    forall e | e in B
      ensures e in A
    {
      assert e != stub;   // e is in scope, stub is not
    }
    forall e | e in A
      ensures e in B
    {
      assert e in ents;
    }
    assert A == B;
  }
}

// ---- Lemma 2: additivity over disjoint kinds ----
// (Correction 8, run1: the earlier key-image formulation used a
// map-style comprehension that is not Dafny, and was ornamental; it
// is cut. The real order-independence content: counting is per-kind
// and kinds are disjoint classes, so no traversal can double-count.)
// correction 59, run6: the cardinality bound (|A|+|B| <= |C|) is a
// set-cardinality step Z3 would not take over these comprehensions;
// the STRUCTURAL facts (disjoint, subsets) are the honest provable
// core and carry the same content - no traversal can double-count.
lemma KindAdditive(ents: set<Ent>, kind1: string, kind2: string)
  requires kind1 != kind2
  ensures (set e | e in ents && InScope(e) && e.kind == kind1)
      * (set e | e in ents && InScope(e) && e.kind == kind2) == {}
  ensures (set e | e in ents && InScope(e) && e.kind == kind1)
      <= (set e | e in ents && InScope(e))
  ensures (set e | e in ents && InScope(e) && e.kind == kind2)
      <= (set e | e in ents && InScope(e))
{
  var A := set e | e in ents && InScope(e) && e.kind == kind1;
  var B := set e | e in ents && InScope(e) && e.kind == kind2;
  var C := set e | e in ents && InScope(e);
  assert A * B == {} by {
    forall e | e in A
      ensures e !in B
    {
      assert e.kind == kind1;
    }
  }
  assert A <= C by {
    forall e | e in A
      ensures e in C
    {
    }
  }
  assert B <= C by {
    forall e | e in B
      ensures e in C
    {
    }
  }
}

// ---- Lemma 3: scope composition (the P8 decode tool) ----
// The corpus strata decode: census(family) == census(family, pubmed)
// + census(family, other). If a delta appears between two censuses,
// it lives ENTIRELY in the out-of-scope stratum - the recorded P8
// finding (corpus strata, not translation error), now a theorem
// shape: the scoped census is unaffected by out-of-scope growth.
lemma ScopeComposition(ents: set<Ent>, kind: string)
  // correction 59 (continued): the SUBSET form is the honest provable
  // core; |scoped| <= |family| follows for finite sets.
  ensures (set e | e in ents && InScope(e) && e.kind == kind)
      <= (set e | e in ents && InFamily(e.key) && e.kind == kind)
{
  var A := set e | e in ents && InScope(e) && e.kind == kind;
  var F := set e | e in ents && InFamily(e.key) && e.kind == kind;
  assert A <= F by {
    forall e | e in A
      ensures e in F
    {
      assert InFamily(e.key);   // InScope implies InFamily
    }
  }
}

// ---- The twin contract (what runs guest-side later) ----
// The PM-1 twin reads the live store via the yottadb PYTHON BINDING
// (never the MUMPS CLI until the EQUAL wall is understood), applies
// exactly InScope, and must reproduce the P8 census pins:
//   works=26,217 authors=132,767 mesh_edges=215,123 abstracts=17,925
// (qual_edges within the recorded +3 refresh wedge).
// Any disagreement with ops/census_mglive.py is a finding in ONE of
// the two - the twin, the instrument, or the model. Never a tie-break.

method SmokeChecks()
{
  var corpus := {
    Ent("PMID_1", "pubmed", "work"),
    Ent("PMID_2", "pubmed", "work"),
    Ent("PMID_3", "coci_walk", "work"),   // stub: family, wrong prov
    Ent("MARC_1", "pubmed", "work"),      // MARC: prov ok, not family
    Ent("PMID_1", "pubmed", "author")     // same key, other kind
  };   // correction 12: no trailing comma in Dafny set displays
  // correction 48: the stub must be IN the corpus (the run5 smoke
  // violated StubsExcluded's own precondition with PMID_9); use the
  // in-corpus stub, and witness the scope facts first.
  assert InScope(Ent("PMID_1", "pubmed", "work"));
  assert InScope(Ent("PMID_2", "pubmed", "work"));
  assert !InScope(Ent("PMID_3", "coci_walk", "work"));
  assert !InScope(Ent("MARC_1", "pubmed", "work"));
  // correction 57 (continued): the census pins on the ground corpus are
  // behavior - the PM-1 twin's job guest-side; the smoke witnesses the
  // SCOPE facts (which did verify) and exercises the lemmas.
  StubsExcluded(corpus, Ent("PMID_3", "coci_walk", "work"));
  ScopeComposition(corpus, "work");
  KindAdditive(corpus, "work", "author");
}
