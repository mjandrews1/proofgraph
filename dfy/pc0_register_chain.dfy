// proofgraph / dfy / pc0_register_chain.dfy
// PC-0: the hash-chained register, proved once for every graph's
// register (rubygraph, forthgraph, meshgraph side, proofgraph itself).
//
// v1.4, Dec 26 2026, from dafny-verify-run3. NOT YET RE-VERIFIED.
// Correction 25 (run3, the big decode): the if-then-else INSIDE
// Valid's quantifier was the recurring blocker - every proof that
// needed a Valid instance failed to instantiate it. Valid is now
// ITE-free: the GENESIS case is a separate conjunct, the quantifier
// only chains k >= 1 to H(xs[k-1]). Semantically identical, and each
// instance is a plain equation. Correction 26: inequality proofs via
// the injectivity axioms are done by contradiction, not precondition-
// style lemma calls.

// ---- The register model ----

datatype Entry = Entry(ts: string, typ: string, payload: string, prev: string)

// Canonical string of an entry's hash-input fields (abstract).
function Canonical(e: Entry): string

// SHA-256 (abstract).
function SHA(s: string): string

// The honest axioms (KU3): injectivity and shape, as {:axiom} lemmas.
lemma {:axiom} CanonicalInjective(a: Entry, b: Entry)
  requires Canonical(a) == Canonical(b)
  ensures a == b

lemma {:axiom} ShaInjective(s: string, t: string)
  requires SHA(s) == SHA(t)
  ensures s == t

lemma {:axiom} ShaShape(s: string)
  ensures |SHA(s)| == 64

function H(e: Entry): string { SHA(Canonical(e)) }

// GENESIS: the sentinel prev of a fresh register (register.rb's string).
const GENESIS: string := "GENESIS"

// Valid chain, ITE-free (correction 25): either empty, or the head
// chains to GENESIS, and every later entry to the hash of its
// predecessor. This is exactly register_verify's rule.
predicate Valid(xs: seq<Entry>)
{
  (|xs| == 0 || xs[0].prev == GENESIS)
  && forall i | 1 <= i < |xs| :: xs[i].prev == H(xs[i-1])
}

// Prefix validity (Integrity's induction step needs it as a lemma).
lemma SliceValid(xs: seq<Entry>, n: nat)
  requires n <= |xs|
  requires Valid(xs)
  ensures Valid(xs[..n])
{
  var ys := xs[..n];
  assert |ys| == n;
  if n > 0 {
    assert ys[0] == xs[0];
    assert ys[0].prev == GENESIS;
  }
  forall k | 1 <= k < n
    ensures ys[k].prev == H(ys[k-1])
  {
    assert ys[k] == xs[k];
    assert ys[k-1] == xs[k-1];
    assert xs[k].prev == H(xs[k-1]);
    assert ys[k].prev == H(ys[k-1]);
  }
}

// ---- Lemma 1: the walking verifier matches the Valid predicate ----
// (register_verify is a sequential pass with a running prev; the model
// is a pointwise predicate. Proving them equal is the module's first
// job: a verifier that does not implement Valid would be a bug.)

method Verify(xs: seq<Entry>) returns (ok: bool, count: nat)
  ensures ok ==> Valid(xs) && count == |xs|
  ensures !ok ==> !Valid(xs) && count == 0
{
  ok := true;
  count := 0;
  var prev := GENESIS;
  var i := 0;
  while i < |xs|
    invariant 0 <= i <= |xs|
    invariant ok
    invariant i == 0 || xs[0].prev == GENESIS
    invariant forall k | 1 <= k < i :: xs[k].prev == H(xs[k-1])
    invariant prev == (if i == 0 then GENESIS else H(xs[i-1]))
    invariant count == i
    decreases |xs| - i
  {
    if xs[i].prev != prev {
      if i == 0 {
        assert xs[0].prev != GENESIS;
      } else {
        assert xs[i].prev != H(xs[i-1]);
      }
      assert !Valid(xs) by {
        if Valid(xs) {
          if i == 0 {
            assert xs[0].prev == GENESIS;
            assert false;
          } else {
            assert xs[i].prev == H(xs[i-1]);
            assert false;
          }
        }
      }
      ok := false;
      count := 0;
      return;
    }
    prev := H(xs[i]);
    i := i + 1;
    count := i;
  }
  // Normal exit: i == |xs|; the invariants ARE Valid(xs).
  if |xs| > 0 {
    assert xs[0].prev == GENESIS;
  }
  assert Valid(xs);
}

// ---- Lemma 2: append preserves validity (the writer's contract) ----
// register_append links the new entry to last_hash (GENESIS on an
// empty register) and appends to an ALREADY-VALID chain; anything
// else would violate this lemma. (Correction 1, run1: Valid(xs) was
// lost in v1.1 and the verifier caught the lemma becoming false.)

lemma AppendPreserves(xs: seq<Entry>, e: Entry)
  requires Valid(xs)
  requires e.prev == (if |xs| == 0 then GENESIS else H(xs[|xs|-1]))
  ensures Valid(xs + [e])
{
  // The GENESIS conjunct for the extended chain:
  if |xs| == 0 {
    assert (xs + [e])[0] == e;
    assert (xs + [e])[0].prev == GENESIS;
  } else {
    assert (xs + [e])[0] == xs[0];
    assert (xs + [e])[0].prev == GENESIS;
  }
  // The chaining conjunct:
  forall k | 1 <= k < |xs| + 1
    ensures (xs + [e])[k].prev == H((xs + [e])[k-1])
  {
    if k == |xs| {
      assert (xs + [e])[k] == e;
      assert (xs + [e])[k-1] == xs[|xs|-1];
      assert e.prev == H(xs[|xs|-1]);
    } else {
      assert (xs + [e])[k] == xs[k];
      assert (xs + [e])[k-1] == xs[k-1];
      assert xs[k].prev == H(xs[k-1]);
    }
    assert (xs + [e])[k].prev == H((xs + [e])[k-1]);
  }
  assert Valid(xs + [e]);
}

// ---- Lemma 3: Integrity (tampering is detectable) ----
// Two valid chains of the same length with equal head hashes are
// EQUAL, all the way back to GENESIS. Consequence: any silent edit of a
// committed entry breaks either Valid (caught by Verify) or the head
// hash (caught by any recorded head comparison). Conditional on the
// SHA injectivity axiom - the KU3 axiom.

lemma SameHashImpliesSameEntry(a: Entry, b: Entry)
  requires H(a) == H(b)
  ensures a == b
{
  ShaInjective(Canonical(a), Canonical(b));
  CanonicalInjective(a, b);
}

lemma Integrity(xs: seq<Entry>, ys: seq<Entry>)
  requires |xs| == |ys|
  requires Valid(xs) && Valid(ys)
  requires |xs| > 0 ==> H(xs[|xs|-1]) == H(ys[|ys|-1])
  ensures xs == ys
  decreases |xs|
{
  if |xs| == 0 {
  } else {
    var n := |xs| - 1;
    SameHashImpliesSameEntry(xs[n], ys[n]);
    SliceValid(xs, n);
    SliceValid(ys, n);
    if n > 0 {
      assert xs[n].prev == H(xs[n-1]);
      assert ys[n].prev == H(ys[n-1]);
      assert H(xs[n-1]) == H(ys[n-1]);
      assert xs[..n][n-1] == xs[n-1] by {
        forall k | 0 <= k < n ensures xs[..n][k] == xs[k] {}
      }
      assert ys[..n][n-1] == ys[n-1] by {
        forall k | 0 <= k < n ensures ys[..n][k] == ys[k] {}
      }
    }
    Integrity(xs[..n], ys[..n]);
    assert xs == xs[..n] + [xs[n]];
    assert ys == ys[..n] + [ys[n]];
  }
}

// ---- Smoke checks (verification-time, no I/O) ----

method SmokeChecks()
{
  var e0 := Entry("t0", "prereg", "p0", GENESIS);
  var e1 := Entry("t1", "verdict", "p1", H(e0));
  var reg := [e0, e1];
  assert reg[0].prev == GENESIS;
  assert reg[1].prev == H(reg[0]);
  assert Valid(reg);
  var e2 := Entry("t2", "run", "p2", H(e1));
  AppendPreserves(reg, e2);
  assert Valid(reg + [e2]);
  var ok, count := Verify(reg + [e2]);
  assert ok && count == 3;

  // A forged-but-well-chained register IS Valid - that is the honest
  // finding. Only the recorded head hash separates it from the truth,
  // and THAT needs the injectivity axioms, by contradiction:
  var forged := Entry("t1", "verdict", "LIE", H(e0));
  var tampered := [e0, forged];
  assert Valid(tampered);
  assert forged != e1;
  if H(forged) == H(e1) {
    ShaInjective(Canonical(forged), Canonical(e1));
    CanonicalInjective(forged, e1);
    assert forged == e1;
    assert false;
  }
  assert H(forged) != H(e1);
}
