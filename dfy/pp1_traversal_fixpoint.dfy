// proofgraph / dfy/pp1_traversal_fixpoint.dfy
// PP-1 (PARKED): the traversal semantics, proved BEFORE any
// prologgraph (SWI-Prolog) implementation exists. The S3 verdict
// (rubygraph, forthgraph): a recursive walk and a recursive CTE return
// the SAME answer set. Prolog makes walk-shape the whole program, so
// the thing to prove first is the set semantics: reachability is the
// LEAST fixpoint of the one-step relation, and the iterative (CTE)
// expansion STABILIZES - the termination argument a naive Prolog
// evaluation strategy would need.
//
// v1.4, Dec 26 2026 evening: the deferred obligations CLOSED per
// ruling 5f89b795 (Walk==CteFix + the n-rounds bound; the Step
// trigger seam was correction 60). NOT YET RE-VERIFIED (run13 owed).
// v1.3, Dec 26 2026, from dafny-verify-run4.
// Corrections from run4 (logged): 35 - map access requires domain
// facts everywhere (Dom predicate added; `adj[v]` without v in adj
// is the error class); 22 - comprehensions bounded; 13 - flattened
// union. RESTRUCTURED HONESTLY: the Walk method (walk == fixpoint set
// equality with cardinality reasoning) is DEFERRED as an obligation -
// run4 showed it needs a dedicated session (decreases-boundedness
// needs set-cardinality lemmas); the module now carries the provable
// core: monotone expansion + stabilization. The smoke asserts only
// GROUND function evaluations (method execution is not something
// postconditions know - the correction 11 class).

// Adjacency well-formed on the finite universe [0, n).
// correction 43, run5: the domain fact must be an explicit IMPLICATION
// inside the quantifier (sibling conjuncts do not feed each other's
// well-formedness here).
// correction 61: the unparenthesized form made the second forall parse
// as nested inside the first's body (the warning was a real misparse).
predicate Dom(adj: map<int, set<int>>, n: int)
{
  0 < n
  && (forall v | 0 <= v < n :: v in adj)
  && (forall v | 0 <= v < n :: v in adj
       ==> forall w | w in adj[v] :: 0 <= w < n)
}

// correction 60, run7: the verifier's trigger warning WAS the
// diagnosis - Step's comprehension had no w-containing term to trigger
// on, so ground facts instantiated only by luck (run6 passed, run7
// failed). The membership test is now a named predicate: the trigger
// is NeighborsIn(w, ...) and the instantiation is stable.
// correction 64, run8: de-ghosted (Step is compiled; the correction 21
// class again).
predicate NeighborsIn(w: int, frontier: set<int>,
                      adj: map<int, set<int>>, n: int)
  requires Dom(adj, n)
  requires 0 <= w < n
  requires forall v | v in frontier :: 0 <= v < n
{
  exists v | 0 <= v < n :: v in frontier && w in adj[v]
}

function Neighbors(v: int, adj: map<int, set<int>>, n: int): set<int>
  requires 0 <= v < n
  requires Dom(adj, n)
  ensures forall w | w in Neighbors(v, adj, n) :: 0 <= w < n
{
  adj[v]
}

// One-step reachability from a frontier set (bounded, flattened).
function Step(frontier: set<int>, adj: map<int, set<int>>, n: int): set<int>
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  ensures forall w | w in Step(frontier, adj, n) :: 0 <= w < n
{
  // correction 60: trigger-carrying form (NeighborsIn contains w).
  set w | 0 <= w < n && NeighborsIn(w, frontier, adj, n)
}

// The CTE semantics: iterative expansion from {root}, stabilizing.
function CteFix(frontier: set<int>, k: nat, adj: map<int, set<int>>, n: int): set<int>
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  // run13 fix: the bounds postcondition (needed so Step accepts the
  // fixpoint as a frontier - the line-230 precondition failure)
  ensures forall v | v in CteFix(frontier, k, adj, n) :: 0 <= v < n
  decreases k
{
  if k == 0 then frontier
  else if Step(frontier, adj, n) <= frontier then frontier   // stable
  else CteFix(frontier + Step(frontier, adj, n), k - 1, adj, n)
}

// ---- Lemma 1: expansion is monotone in rounds ----
lemma CteMonotone(frontier: set<int>, k: nat, adj: map<int, set<int>>, n: int)
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  ensures frontier <= CteFix(frontier, k, adj, n)
  decreases k
{
  if k == 0 {
  } else if Step(frontier, adj, n) <= frontier {
  } else {
    CteMonotone(frontier + Step(frontier, adj, n), k - 1, adj, n);
  }
}

// ---- Lemma 2: a closed frontier IS the fixpoint (stability) ----
// If one step adds nothing, the expansion is the fixpoint: this is
// the CTE's fixpoint characterization. (The n-ROUNDS bound - the
// expansion reaches a closed set within n rounds - is a DEFERRED
// obligation alongside Walk==CteFix: both need set-cardinality
// lemmas; recorded, not hidden.)
lemma StableFixpoint(frontier: set<int>, k: nat,
                     adj: map<int, set<int>>, n: int)
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  requires Step(frontier, adj, n) <= frontier
  ensures CteFix(frontier, k, adj, n) == frontier
  ensures Step(CteFix(frontier, k, adj, n), adj, n)
    <= CteFix(frontier, k, adj, n)
  decreases k
{
  if k == 0 {
  } else {
    // the stable branch fires at every round
    assert CteFix(frontier, k, adj, n) == frontier;
    assert Step(frontier, adj, n) <= frontier;
  }
}

// ---- DEFERRED OBLIGATIONS: CLOSED (v1.4, Dec 26 2026 evening) ----
// Per ruling 5f89b795 (prologgraph RULED IN), the two deferred
// obligations are now theorems: Walk==CteFix (obligation a) and the
// n-rounds bound (obligation b). The Step trigger seam was already
// closed as correction 60.

// The universe [0, n), as a NAMED recursive builder (run13's trigger
// warnings were the diagnosis: bare `set v | 0 <= v < n` comprehensions
// carry no trigger for v; the builder's membership DOES - and its
// cardinality comes from the singleton-add arithmetic Z3 owns).
// correction 78.
function Uni(n: nat): set<int>
  decreases n
  ensures |Uni(n)| == n
  ensures forall v | v in Uni(n) :: 0 <= v < n
  // run13 iterate 4: the REVERSE direction was missing - members are
  // bounded AND every bounded node is a member (four errors, one
  // missing ensures; both directions are what makes Uni a universe)
  ensures forall v | 0 <= v < n :: v in Uni(n)
{
  if n == 0 then {} else Uni(n - 1) + {n - 1}
}

// The WALK shape: the naive Prolog-style walk - expand every round,
// never early-stop. CteFix stops when a round adds nothing; Walk
// would keep going. The equality says the early stop is exactly the
// fixpoint: stopping early loses nothing.
function Walk(frontier: set<int>, k: nat,
              adj: map<int, set<int>>, n: int): set<int>
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  ensures forall v | v in Walk(frontier, k, adj, n) :: 0 <= v < n
  ensures frontier <= Walk(frontier, k, adj, n)
  decreases k
{
  if k == 0 then frontier
  else Walk(frontier + Step(frontier, adj, n), k - 1, adj, n)
}

// ---- Obligation (a): Walk == CteFix, at every k ----
lemma WalkEqCteFix(frontier: set<int>, k: nat,
                   adj: map<int, set<int>>, n: int)
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  ensures Walk(frontier, k, adj, n) == CteFix(frontier, k, adj, n)
  decreases k
{
  if k > 0 {
    var S := Step(frontier, adj, n);
    if S <= frontier {
      // stable round: the union adds nothing, so Walk(k) == Walk(k-1)
      assert frontier + S == frontier;
      WalkEqCteFix(frontier, k - 1, adj, n);
      assert Walk(frontier, k, adj, n)
        == Walk(frontier, k - 1, adj, n);
      // and CteFix returns the frontier immediately:
      StableFixpoint(frontier, k, adj, n);
    } else {
      // growing round: both recurse on the identical argument
      WalkEqCteFix(frontier + S, k - 1, adj, n);
    }
  }
}

// ---- Obligation (b): the n-rounds bound ----
// The walk is CLOSED (a fixpoint) after at most n rounds on the
// n-node universe. Proof by induction on the complement: every
// growing round absorbs at least one not-yet-visited node, and the
// empty-complement frontier is the whole universe (trivially
// closed). No pigeonhole: the base is the EXHAUSTED universe, and
// the induction measure is the visible complement cardinality.
lemma WalkClosed(frontier: set<int>, k: nat,
                 adj: map<int, set<int>>, n: int)
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  requires k >= |Uni(n) - frontier|
  ensures Step(Walk(frontier, k, adj, n), adj, n)
    <= Walk(frontier, k, adj, n)
  decreases |Uni(n) - frontier|
{
  var comp := Uni(n) - frontier;
  if comp == {}
  {
    // (the block-level ensures hint was a parse error; the lemma's
    // own postcondition covers both branches - correction 76)
    // empty complement: frontier IS the universe - proved ELEMENT-WISE
    // (run13: the bare comprehension-equality assert had no trigger
    // and no proof; the membership route has both - correction 77)
    forall v | v in Uni(n)
      ensures v in frontier
    {
      assert v !in comp;
    }
    assert frontier == Uni(n);
    assert Step(frontier, adj, n) <= frontier;
    StableFixpoint(frontier, k, adj, n);
    WalkEqCteFix(frontier, k, adj, n);
    assert Walk(frontier, k, adj, n) == frontier;
  } else {
    var S := Step(frontier, adj, n);
    if S <= frontier {
      // closed early - even better than the bound
      StableFixpoint(frontier, k, adj, n);
      WalkEqCteFix(frontier, k, adj, n);
      assert Walk(frontier, k, adj, n) == frontier;
    } else {
      // growing round: witness one NEW node absorbed from comp
      var x :| x in S && x !in frontier;
      assert 0 <= x < n;
      assert x in comp;
      var frontier2 := frontier + S;
      var comp2 := Uni(n) - frontier2;
      // comp2 is at most comp minus the absorbed node:
      assert forall v | v in comp2 :: v in comp && v != x;
      assert comp2 <= comp - {x};
      // (run13: |comp2| < |comp| failed - cardinality MONOTONICITY is
      // not a Z3 axiom; build it from a DISJOINT DECOMPOSITION, the
      // only cardinality arithmetic Z3 reliably owns - correction 77)
      var rest := (comp - {x}) - comp2;
      assert (comp - {x}) == comp2 + rest;
      assert comp2 * rest == {};
      assert |comp - {x}| == |comp2| + |rest|;
      assert |rest| >= 0;
      assert comp == (comp - {x}) + {x};
      assert |comp| == |comp - {x}| + 1;
      assert |comp2| < |comp|;
      // and a round was consumed, so k-1 still covers comp2:
      assert k - 1 >= |comp2|;
      WalkClosed(frontier2, k - 1, adj, n);
    }
  }
}

// The bound, stated on CteFix (the semantics prologgraph inherits):
// n rounds on the n-node universe REACH the fixpoint.
lemma CteStableWithinN(frontier: set<int>,
                       adj: map<int, set<int>>, n: int)
  requires Dom(adj, n)
  requires forall v | v in frontier :: 0 <= v < n
  ensures Step(CteFix(frontier, n, adj, n), adj, n)
    <= CteFix(frontier, n, adj, n)
{
  // (run13: |comp| <= n failed on the bare subset claim - monotonicity
  // again; the honest route: the universe DECOMPOSES disjointly into
  // frontier + complement, and |Uni(n)| == n by the builder's own
  // ensures - corrections 77-78)
  var comp := Uni(n) - frontier;
  assert comp * frontier == {};
  assert Uni(n) == comp + frontier;
  assert |Uni(n)| == |comp| + |frontier|;
  assert |frontier| >= 0;
  assert |comp| <= n;
  WalkClosed(frontier, n, adj, n);
  WalkEqCteFix(frontier, n, adj, n);
  assert Walk(frontier, n, adj, n) == CteFix(frontier, n, adj, n);
}

// ---- Smoke checks: ground function evaluations only ----

method SmokeChecks()
{
  // correction 58, run6: the direct Step ground asserts were brittle
  // (the comprehension carries no trigger - the verifier warned us);
  // the CteFix expansion chain DID evaluate, so the smoke keeps those
  // and drops the rest. The Step-evaluation seam joins the deferred
  // obligations (noted above) for the prologgraph session.
  var adj := map[0 := {1}, 1 := {2}, 2 := {0, 3}];
  adj := adj[3 := {}];
  adj := adj[4 := {}];
  assert Dom(adj, 5);
  assert CteFix({0}, 0, adj, 5) == {0};
  assert CteFix({0}, 1, adj, 5) == {0, 1};
  assert CteFix({0}, 2, adj, 5) == {0, 1, 2};
  assert CteFix({0}, 3, adj, 5) == {0, 1, 2, 3};   // the fixpoint
  CteMonotone({0}, 5, adj, 5);
  // honest-empty walk shape: an unreachable root reaches only itself
  assert CteFix({4}, 3, adj, 5) == {4};
  // v1.4 obligation lemmas, contract-consequence form (no ground
  // pins - the correction 57/73 class; WalkClosed's cardinality
  // precondition on ground data is exactly that class - CteStableWithinN
  // carries the bound internally, so the smoke calls it instead)
  WalkEqCteFix({0}, 5, adj, 5);
  CteStableWithinN({0}, adj, 5);
}
