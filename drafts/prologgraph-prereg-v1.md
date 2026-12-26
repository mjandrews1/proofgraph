# prologgraph prereg v1 (DRAFT, Dec 26 2026)

Status: RULED IN by Mark, Dec 26 2026 (the proofgraph register records
the ruling). This draft stages in proofgraph/drafts/ until the
prologgraph repo exists; MOVE IT THERE UNCHANGED at genesis, then
freeze. Ruling in ALSO triggers PP-1's three deferred obligations
(see the proofgraph register): Walk==CteFix, the n-rounds
stabilization bound, and the Step trigger seam (resolved as correction
60; the seam is now named in the module).

## What prologgraph is

The fifth graph product and service, a peer to meshgraph-ils,
rubygraph, forthgraph, (and now luagraph): the same S1-S5 slice over
the same 2026 pins, built in ONE stack: SWI-Prolog + SQLite. The
fixpoint semantics the service will rely on are ALREADY PROVED in
proofgraph (dfy/pp1_traversal_fixpoint.dfy): reachability as the
least fixpoint, monotone expansion, stable-fixpoint closure - the
referee's theorem is the build's foundation.

## Preregistered questions (G1-G6)

- G1: Can the Prolog stack reproduce the register chain? (pc0 proved.)
- G2: Can the Prolog stack load the 2026 corpus at the four EXACT
  pins (31110 / 76 / 65360 / 633885, dupes 0, divergence 0)?
- G3: Traversal: does the Prolog reachability implementation match
  the PROVED fixpoint semantics (CteFix/Step) - with the Walk==
  CteFix obligation closed in Dafny FIRST (see deferred obligations)?
- G4: Census: the pm1 v1.2 rule, as the instrument and twin state it.
- G5: Register integrity: chain verifies, twin catches faults.
- G6: The seam log: every place Prolog's semantics differ from the
  siblings' is a register entry.

## Pins (2026, the estate's standing set)

Same as the siblings (see drafts/luagraph-prereg-v1.md): staging shas
print at load, never assumed.

## Deferred obligations owed by the ruling (close in Dafny FIRST)

1. Walk==CteFix: define the iterative expansion Walk(frontier, k) and
   prove it equals the proved CteFix at every k.
2. The n-rounds bound: CteFix(S, n, adj, n) is stable (== CteFix at
   n+1) for the n-node domain - the stabilization theorem.
3. Step trigger seam: CLOSED by correction 60 (NeighborsIn); recorded
   here because the ruling names it.

## Stack questions to answer by RUN, not by claim

- SWI-Prolog's SQLite interface (swipl's odbc vs sqlite3 packs) and
  its transaction semantics.
- Prolog's tabling vs the fixpoint iteration: where tabling IS the
  fixpoint and where it differs (a G3 seam, logged).
- Determinism of the counters under Prolog's evaluation order.

Genesis sequence (when the repo exists): git init, prereg freeze,
register.rb port (WITH mkdir_p), then S1. The PP-1 obligation closure
is a proofgraph session BEFORE or alongside S1.
