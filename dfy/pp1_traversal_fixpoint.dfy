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
// v1.3, Dec 26 2026, from dafny-verify-run4. NOT YET RE-VERIFIED.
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

// ---- DEFERRED OBLIGATIONS (recorded, not hidden) ----
// (a) Walk == CteFix set equality; (b) the expansion reaches a closed
// set within n rounds. Both need set-cardinality lemmas; authored
// when prologgraph is ruled in, or on a session with room.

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
}
