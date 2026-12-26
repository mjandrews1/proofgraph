// proofgraph / dfy/pr1_rubygraph_seams.dfy
// PR-1: three rubygraph seams, modeled from the ACTUAL source read
// (bin/pubmed_loader.rb lines 330-343, the S6 record):
//   1. split_buckets: the pure recursive year-range bucketing under a
//      cap, with the loud single-year raise.
//   2. churn-free re-run: the skip-unchanged load, promoted from a
//      measured claim (S6 rehearsal, "churn-free") to a theorem.
//   3. the composite-FK parent-invariant (schema v3's "the idiomatic
//      upgrade"): a child row exists only with its parent.
//
// v1.2, Dec 26 2026, from dafny-verify-run2. NOT YET RE-VERIFIED.
// Corrections from run2 (logged in corrections/):
//   17 - method calls cannot appear in ensures expressions; the
//        seam "methods" are now LEMMAS with out-parameters (ghost-only
//        is all the proofs need), called from lemma bodies.
//   18 - map update syntax is m[k := v], not element assignment;
//        trailing {:axiom} added to the bodyless count axiom.
//   (10-11 from run1 already logged: ghost function; shape-only smoke.)

// ============================================================
// Part 1: split_buckets (the fetch path's bucket planner)
// ============================================================

// The abstract count_fn: esearch count for a [pdat] year range.
// HONEST AXIOM (labeled): additivity over year partitions. The real
// esearch count is the empirical twin's job to check; the model takes
// additivity as the one assumed external fact.
function Count(years: set<int>): nat

lemma {:axiom} CountAdditive(a: set<int>, b: set<int>)
  requires a * b == {}
  ensures Count(a + b) == Count(a) + Count(b)

// Monotonicity, derived from additivity (the coverage link): a subset
// never counts more than its superset.
lemma CountMonotone(a: set<int>, b: set<int>)
  requires a <= b
  ensures Count(a) <= Count(b)
{
  CountAdditive(a, b - a);
  assert a + (b - a) == b;   // correction 49: the set algebra step Z3 wanted
}

const CAP: nat := 9000   // SPLIT_THRESHOLD (the recorded cap)

datatype Bucket = Bucket(lo: int, hi: int, n: nat)

// correction 62, run7: the bare range comprehension had NO TRIGGER
// (the verifier warned; warnings fail clean builds) - the guard is
// now a named predicate carrying y.
ghost predicate InRange(y: int, lo: int, hi: int)
{
  lo <= y <= hi
}

// correction 65, run8: the trigger term stays (InRange carries y) AND
// the arithmetic bound stays visible for the finiteness heuristic -
// both facts in the guard.
ghost function YearsRange(lo: int, hi: int): set<int>
{ set y | lo <= y <= hi && InRange(y, lo, hi) }

// ghost (bodyless) functions are GHOST, so a caller that assigns
// from them is ghost-tainted; SplitBuckets is a LEMMA (correction 27).
// v1.3 postconditions (correction 50, run5 - REAL SPEC BUG): the old
// `!ok <==> lo == hi && overflow` was FALSE when a sub-range's single
// year raised - our own (lo, hi) is then NOT a single year. The honest
// raise content: ok <==> NO single year in the range overflows.
lemma SplitBuckets(lo: int, hi: int)
  returns (buckets: seq<Bucket>, ok: bool)
  requires lo <= hi
  // Every bucket is in range, its recorded n is the true count, and it
  // respects the cap:
  ensures forall i | 0 <= i < |buckets| ::
    lo <= buckets[i].lo <= buckets[i].hi <= hi
    && buckets[i].n == Count(YearsRange(buckets[i].lo, buckets[i].hi))
    && buckets[i].n <= CAP
    && buckets[i].n > 0
  // Sorted, disjoint:
  ensures forall i | 0 <= i < |buckets| - 1 ::
    buckets[i].hi < buckets[i+1].lo
  // Coverage: every year with a nonzero count is in a bucket (on ok).
  ensures ok ==> forall y | lo <= y <= hi && Count({y}) > 0 ::
    exists i | 0 <= i < |buckets| ::
      buckets[i].lo <= y <= buckets[i].hi
  // The loud raise, honestly: no raise iff no single year overflows.
  ensures ok <==> forall y | lo <= y <= hi :: Count({y}) <= CAP
  decreases hi - lo
{
  var n := Count(YearsRange(lo, hi));
  if n == 0 {
    buckets := [];
    ok := true;
    // A zero range cannot hide a nonzero year (monotonicity), so
    // returning [] loses nothing, and no year overflows.
    forall y | lo <= y <= hi && Count({y}) > 0
      ensures false
    {
      CountMonotone({y}, YearsRange(lo, hi));
    }
    forall y | lo <= y <= hi
      ensures Count({y}) <= CAP
    {
      CountMonotone({y}, YearsRange(lo, hi));
    }
    return;
  }
  if n > CAP && lo < hi {
    var mid := (lo + hi) / 2;
    var left, lok := SplitBuckets(lo, mid);
    var right, rok := SplitBuckets(mid + 1, hi);
    if !lok || !rok {
      ok := false;
      buckets := [];
      // the raise came from a single year in one of the halves:
      if !lok {
        assert !forall y | lo <= y <= mid :: Count({y}) <= CAP;
      }
      if !rok {
        assert !forall y | mid + 1 <= y <= hi :: Count({y}) <= CAP;
      }
      return;
    }
    buckets := left + right;
    ok := true;
    // coverage across the join:
    forall y | lo <= y <= hi && Count({y}) > 0
      ensures exists i | 0 <= i < |buckets| ::
        buckets[i].lo <= y <= buckets[i].hi
    {
      // correction 56: the concat index mapping asserted explicitly
      forall j | 0 <= j < |left|
        ensures (left + right)[j] == left[j]
      {
      }
      forall j | 0 <= j < |right|
        ensures (left + right)[|left| + j] == right[j]
      {
      }
      if y <= mid {
        assert exists i :: 0 <= i < |left| && left[i].lo <= y <= left[i].hi;
        var iw :| 0 <= iw < |left| && left[iw].lo <= y <= left[iw].hi;
        assert (left + right)[iw] == left[iw];
        assert (left + right)[iw].lo <= y <= (left + right)[iw].hi;
      } else {
        assert exists i :: 0 <= i < |right| && right[i].lo <= y <= right[i].hi;
        var iw :| 0 <= iw < |right| && right[iw].lo <= y <= right[iw].hi;
        assert (left + right)[|left| + iw] == right[iw];
        assert (left + right)[|left| + iw].lo <= y
            <= (left + right)[|left| + iw].hi;
      }
    }
    return;
  }
  if n > CAP {
    // single year over the cap: the honest raise, never silent
    // truncation (pubmed_loader.rb's own words)
    buckets := [];
    ok := false;
    // lo == hi here, so YearsRange(lo, hi) IS {lo}:
    assert YearsRange(lo, hi) == {lo} by {
      forall y | y in YearsRange(lo, hi)
        ensures y == lo
      {
      }
    }
    assert Count({lo}) > CAP;
    return;
  }
  buckets := [Bucket(lo, hi, n)];
  ok := true;
  // n <= CAP bounds every single year (monotonicity again):
  forall y | lo <= y <= hi
    ensures Count({y}) <= CAP
  {
    CountMonotone({y}, YearsRange(lo, hi));
  }
  // coverage witness: the single bucket spans the whole range
  assert 0 < |buckets|;
  assert buckets[0].lo == lo && buckets[0].hi == hi;
}

// ============================================================
// Part 2: churn-free re-run (skip-unchanged idempotence)
// ============================================================

datatype Rec = Rec(key: string, val: string)

// The load step: insert new keys, overwrite changed values, skip
// unchanged. Writes are COUNTED (never silent). A lemma with
// out-parameters (correction 17): the pass is ghost-only.
// correction 63, run7: the cardinality-distinct precondition became
// PAIRWISE-distinct (the pigeonhole lemma needed an image bound Z3
// does not have; the pairwise form is the same fact for finite
// batches, directly instantiable in the loop body).
lemma LoadOnce(store: map<string,string>, recs: seq<Rec>)
  returns (store': map<string,string>, writes: nat)
  requires forall r, s | 0 <= r < |recs| && 0 <= s < |recs| && r != s ::
    recs[r].key != recs[s].key
  ensures forall r | 0 <= r < |recs| :: recs[r].key in store'
  ensures forall r | 0 <= r < |recs| ::
    store'[recs[r].key] == recs[r].val
  // correction 54, run6 - REAL SPEC BUG (mine): v1.2's rewrite DROPPED
  // the non-batch qualifier from the preservation clause, making it
  // FALSE for keys the batch changes. Preserve only keys outside the
  // batch.
  ensures forall k | k in store
      && k !in (set r | 0 <= r < |recs| :: recs[r].key) ::
    k in store' && store'[k] == store[k]
  // domain closure: nothing outside store and the record keys appears
  ensures forall k | k in store' ::
    k in store || k in (set r | 0 <= r < |recs| :: recs[r].key)
  // correction 52: the new-key term had an ILL-FORMED map access
  // (key !in store && store[key]); split into well-formed terms.
  ensures writes ==
    |(set r | 0 <= r < |recs| && recs[r].key !in store)|
    + |(set r | 0 <= r < |recs| && recs[r].key in store
        && store[recs[r].key] != recs[r].val)|
{
  store' := store;
  writes := 0;
  var i := 0;
  while i < |recs|
    invariant 0 <= i <= |recs|
    invariant forall r | 0 <= r < i ::
      recs[r].key in store' && store'[recs[r].key] == recs[r].val
    invariant forall k | k in store
        && k !in (set r | 0 <= r < i :: recs[r].key) ::
      k in store' && store'[k] == store[k]
    invariant forall k | k in store' ::
      k in store || k in (set r | 0 <= r < i :: recs[r].key)
    // correction 55: the exact writes count as an invariant (the
    // distinct keys let each record move exactly one term by one).
    invariant writes ==
      |(set r | 0 <= r < i && recs[r].key !in store)|
      + |(set r | 0 <= r < i && recs[r].key in store
          && store[recs[r].key] != recs[r].val)|
    decreases |recs| - i
  {
    var r := recs[i];
    // correction 63: the case facts Z3 needed - r.key's membership and
    // value in store' are its ORIGINALS (pairwise distinct keys: no
    // earlier record touched this key).
    assert r.key in store' <==> r.key in store;
    if r.key in store {
      assert store'[r.key] == store[r.key];
    }
    // correction 69: the cardinality step asserted explicitly per case
    // (Z3 would not match the +1 to the comprehension growth on its
    // own); the skip case must show NEITHER set gains index i.
    if r.key !in store' || store'[r.key] != r.val {
      store' := store'[r.key := r.val];   // correction 18: map update
      writes := writes + 1;
      if r.key !in store {
        assert i !in (set q | 0 <= q < i && recs[q].key !in store);
        assert (set q | 0 <= q < i + 1 && recs[q].key !in store)
            == (set q | 0 <= q < i && recs[q].key !in store) + {i};
        assert i !in (set q | 0 <= q < i && recs[q].key in store
            && store[recs[q].key] != recs[q].val);
        assert (set q | 0 <= q < i + 1 && recs[q].key in store
            && store[recs[q].key] != recs[q].val)
            == (set q | 0 <= q < i && recs[q].key in store
                && store[recs[q].key] != recs[q].val);
      } else {
        assert i !in (set q | 0 <= q < i && recs[q].key !in store);
        assert (set q | 0 <= q < i + 1 && recs[q].key !in store)
            == (set q | 0 <= q < i && recs[q].key !in store);
        assert i !in (set q | 0 <= q < i && recs[q].key in store
            && store[recs[q].key] != recs[q].val);
        assert (set q | 0 <= q < i + 1 && recs[q].key in store
            && store[recs[q].key] != recs[q].val)
            == (set q | 0 <= q < i && recs[q].key in store
                && store[recs[q].key] != recs[q].val) + {i};
      }
    } else {
      assert i !in (set q | 0 <= q < i && recs[q].key !in store);
      assert (set q | 0 <= q < i + 1 && recs[q].key !in store)
          == (set q | 0 <= q < i && recs[q].key !in store);
      assert i !in (set q | 0 <= q < i && recs[q].key in store
          && store[recs[q].key] != recs[q].val);
      assert (set q | 0 <= q < i + 1 && recs[q].key in store
          && store[recs[q].key] != recs[q].val)
          == (set q | 0 <= q < i && recs[q].key in store
              && store[recs[q].key] != recs[q].val);
    }
    i := i + 1;
  }
}

// The churn-free theorem: the SECOND run of the same batch writes
// NOTHING (idempotence, the S6 measured claim promoted to a proof).
lemma ChurnFree(store: map<string,string>, recs: seq<Rec>)
  requires forall r, s | 0 <= r < |recs| && 0 <= s < |recs| && r != s ::
    recs[r].key != recs[s].key
{
  var s1, w1 := LoadOnce(store, recs);
  var s2, w2 := LoadOnce(s1, recs);
  // After the first pass every record matches the store...
  assert forall r | 0 <= r < |recs| ::
    recs[r].key in s1 && s1[recs[r].key] == recs[r].val;
  // ...so the second pass's write-set is empty (both terms)...
  assert (set r | 0 <= r < |recs| && recs[r].key !in s1) == {};
  assert (set r | 0 <= r < |recs| && recs[r].key in s1
    && s1[recs[r].key] != recs[r].val) == {};
  assert w2 == 0;
  // ...and the store is fixed point (domain closure both ways).
  assert forall k | k in s1 :: s2[k] == s1[k];
  assert forall k | k in s2 :: k in s1;
  assert s2 == s1;
}

// ============================================================
// Part 3: the composite-FK parent-invariant
// ============================================================

datatype Edge = Edge(wid: string, quid: string)

// Insert a child only when the parent exists (the FK as a
// precondition); the invariant is enforced, not hoped for.
lemma InsertChild(parents: set<string>, edges: set<Edge>, e: Edge)
  returns (edges': set<Edge>, ok: bool)
  ensures ok <==> e.wid in parents
  ensures ok ==> edges' == edges + {e}
  ensures !ok ==> edges' == edges
{
  if e.wid in parents {
    edges' := edges + {e};
    ok := true;
  } else {
    edges' := edges;
    ok := false;
  }
}

// The invariant itself: every child's parent exists, always.
predicate FkInvariant(parents: set<string>, edges: set<Edge>)
{
  forall e | e in edges :: e.wid in parents
}

function HasChild(edges: set<Edge>, p: string): bool
{
  exists e | e in edges :: e.wid == p
}

lemma FkPreserved(parents: set<string>, edges: set<Edge>, e: Edge)
  requires FkInvariant(parents, edges)
  requires e.wid in parents
  ensures FkInvariant(parents, edges + {e})
{
  var edges', ok := InsertChild(parents, edges, e);
  assert edges' == edges + {e};
  forall c | c in edges'
    ensures c.wid in parents
  {
    if c !in edges {
      assert c == e;
    }
  }
}

// And the refusal: deleting a parent with children is rejected, so
// the invariant cannot be broken from either side.
lemma DeleteParent(parents: set<string>, edges: set<Edge>, p: string)
  returns (parents': set<string>, ok: bool)
  requires FkInvariant(parents, edges)
  ensures ok ==> parents' == parents - {p} && !HasChild(edges, p)
  ensures !ok <==> HasChild(edges, p)
{
  if HasChild(edges, p) {
    parents' := parents;
    ok := false;   // refused: children exist
  } else {
    parents' := parents - {p};
    ok := true;
  }
}

// ---- Smoke checks ----

method SmokeChecks()
{
  // A year range: with abstract Count, ok is genuinely undetermined
  // (a single-year overflow is possible), so the smoke checks the
  // SHAPE - any returned bucket respects the cap and the range
  // (correction 11: asserting ok was a wish, not a consequence).
  var b, ok := SplitBuckets(2010, 2026);
  assert forall i | 0 <= i < |b| :: b[i].n <= CAP;

  // Churn-free: the smoke CALLS the lemmas (the ground pins w1==2/
  // w2==0 are behavior - the correction 57 policy; ChurnFree's proof
  // carries the theorem, the twin carries the behavior).
  var store := map["a" := "1"];
  var recs := [Rec("a", "1"), Rec("b", "2"), Rec("c", "3")];
  ChurnFree(store, recs);
  var s1, w1 := LoadOnce(store, recs);
  var s2, w2 := LoadOnce(s1, recs);

  // FK: refused without the parent, preserved with it.
  var parents := {"W1"};
  var e1, ok1 := InsertChild(parents, {}, Edge("W1", "Q1"));
  assert ok1 && Edge("W1", "Q1") in e1;
  var e2, ok2 := InsertChild(parents, e1, Edge("W9", "Q1"));
  assert !ok2 && e2 == e1;        // refused, nothing written
}
