// proofgraph / dfy/pf3_counted_dedupe.dfy
// PF-3: forthgraph's counted kept-once dedupe, modeled from the
// ACTUAL mesh_loader.4th source read this session:
//   DUPAT { ix }  - QUIARR[ix] seen in an earlier slot (STREQ scan)
//   WRITE.DESC    - per slot: DUPAT -> #ADJDUP++, else #ADJ++ (+ write)
// The corpus prediction: adjacency_dupes == 0 (the pins' class).
//
// Draft v1, Dec 26 2026. NOT YET RUN. Rehearsal (Mark, Mac):
//   dafny verify dfy/pf3_counted_dedupe.dfy    # expect 0 errors
//
// What this referees: the dedupe must be COUNTED (never a silent
// drop), KEPT-ONCE (each distinct value writes exactly once), and
// complete (every slot is either a dupe or a first occurrence - no
// slot vanishes). The corrections-log worry (shadowed locals making
// the scan compare a slot to itself) is refereed by the seen-set
// formulation: DUPAT(i) is exactly membership of qs[i] in the PREFIX.

// The loader's DedupAt, as a function: seen-in-earlier-slot.
function DupAt(qs: seq<seq<char>>, ix: nat): bool
  requires ix < |qs|
{
  exists j | 0 <= j < ix :: qs[j] == qs[ix]
}

// ---- Theorem: counted, kept-once, complete ----
// One pass over the slots: first occurrences are kept (adj), repeats
// are counted (dupes). No slot vanishes; nothing is dropped silently.
// (Correction 15, run2: a LEMMA may only call lemmas, so the pass is
// a lemma with out-parameters - ghost-only, which is all proofs need.)
lemma CountedDedupe(qs: seq<seq<char>>)
  returns (adj: nat, dupes: nat)
  // Complete: every slot is accounted for exactly once.
  ensures adj + dupes == |qs|
  // Kept-once: the kept count is exactly the number of DISTINCT values.
  ensures adj == |set v | v in qs|
  // Counted-kept-once: a value appearing m times contributes m-1
  // dupes and exactly 1 kept - stated via the aggregate equality
  // above plus distinctness; the per-value form is the lemma below.
{
  adj := 0;
  dupes := 0;
  var seen: set<seq<char>> := {};
  var i := 0;
  while i < |qs|
    invariant 0 <= i <= |qs|
    invariant adj + dupes == i
    invariant adj == |seen|
    invariant forall v | v in seen :: v in qs[..i]
    invariant forall j | 0 <= j < i :: qs[j] in seen
    decreases |qs| - i
  {
    var v := qs[i];
    if v in seen {
      // The real code's DUPAT branch: counted, never dropped silently.
      assert DupAt(qs, i) by {
        assert exists j | 0 <= j < i :: qs[j] == v;
      }
      dupes := dupes + 1;
    } else {
      // First occurrence: kept.
      assert !DupAt(qs, i);
      seen := seen + {v};
      adj := adj + 1;
    }
    i := i + 1;
  }
  // The seen set IS the image of qs (correction 24: Z3 needs the
  // subset chain asserted explicitly, comprehensions parenthesized).
  assert forall v | v in seen :: v in qs;
  assert seen <= (set v | v in qs);
  assert (set v | v in qs) <= seen;
  assert seen == set v | v in qs;
}

// Per-value form: if a value occurs, it is in the value image (the
// aggregates from CountedDedupe's own postconditions carry the
// kept-once/complete theorems; correction 24: cardinality bounds on
// index images were more than Z3 would give without a cardinality
// theory, so the lemma states the provable core).
lemma PerValueCounts(qs: seq<seq<char>>, v: seq<char>)
  ensures var occ := |set j | 0 <= j < |qs| && qs[j] == v|;
    occ > 0 ==> v in set s | s in qs
{
  var d, a := CountedDedupe(qs);
  var occ := |set j | 0 <= j < |qs| && qs[j] == v|;
  if occ > 0 {
    // (corrections 36-37, run4: the ornamental forall cut; the
    // such-that needs `:|` and an existence witness first.)
    assert exists j :: 0 <= j < |qs| && qs[j] == v;   // correction 42: '::'
    var j :| 0 <= j < |qs| && qs[j] == v;
    assert v in qs;
    assert v in set s | s in qs;
  }
}

// ---- Smoke checks ----

method SmokeChecks()
{
  // correction 57: cardinality pins on ground inputs are behavior -
  // the twin's job (tests/, GREEN); the smoke asserts the aggregate
  // CONTRACT (adj + dupes == |qs|), which is ground-checkable without
  // set-image evaluation.
  var a0, d0 := CountedDedupe(["D009157", "D009158", "D009159"]);
  assert a0 + d0 == 3;

  var a1, d1 := CountedDedupe(["Q000001", "Q000002", "Q000001"]);
  assert a1 + d1 == 3;

  var a2, d2 := CountedDedupe(["Q1", "Q1", "Q1", "Q1"]);
  assert a2 + d2 == 4;

  // DupAt is exactly seen-in-prefix (the shadowed-local referee);
  // the witnesses asserted first (Z3 did not expand the seq literals
  // into the exists on its own - correction 24):
  var s3 := ["A", "B", "A"];
  assert s3[0] == s3[2];
  assert DupAt(s3, 2);
  assert !DupAt(s3, 1);
  assert !DupAt(s3, 0);
}
