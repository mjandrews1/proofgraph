# proofgraph

All lowercase, deliberate (the meshgraph naming decision applies).
Created Dec 26 2026 at Mark's request. The **Dafny referee layer** for the
graph estate: NOT a peer product or service, but the shared proof and
bug-finding instrument for

- a) **meshgraph-ils** (production peer; census semantics model)
- b) **rubygraph** (register/register seams, loader invariants)
- c) **forthgraph** (hand-rolled loader logic, the highest-yield target)
- d) **luagraph** (Tarantool Lua 5.1; specs authored and PARKED pending
  the luagraph ruling)
- e) **prologgraph** (SWI-Prolog; specs authored and PARKED pending the
  prologgraph ruling)

Rulings (Mark, Dec 26 2026): sibling repo `~/Projects/proofgraph`; full
sibling instrument posture (prereg + hash-chained register + corrections
log); PL-1 and PP-1 authored and parked now.

## Non-goals (standing)

- Never writes to any graph's store, never touches a guest, never serves.
- Not a product: no loader, no store, no routes of its own.
- Dafny verifies MODELS, not runtimes: REXML, sqlite3, the pForth kernel,
  Tarantool's C storage stay outside the proof boundary; the existing
  instruments (probes, printed totals, byte-exact gates) remain in
  charge at that seam.

## Method (the Rubicon / dop-crud precedent)

1. **Author** a small pure Dafny model of the target logic
   (hash chain, digit parser, XML byte recognizer, census scoping,
   serving contracts).
2. **Verify** on the Mac (`dafny verify dfy/<module>.dfy`; Dafny is the
   Homebrew install, `brew install dafny` per the m1 toolchain).
3. **Extract** a runnable twin (`dafny translate --target python`) and
   **differential-test** it against the real implementation on real
   data (the live registers, the staged MeSH 2026 bytes, the meshgraph
   guest store via the binding path).
4. **Register** the verdict in proofgraph's own hash-chained register;
   any real bug found is ALSO entered in the victim graph's corrections
   ledger.

No verdict without a run, no run without a prereg.

## Module map

| Module | Target | Status |
|---|---|---|
| PC-0 `dfy/pc0_register_chain.dfy` | all (register chain) | **VERIFIED** (Dafny 4.11.0, run 4, 10/0) |
| PF-1 `dfy/pf1_buf_to_n.dfy` | forthgraph BUF>N | **VERIFIED** (run 7, 19/0) |
| PF-2 `dfy/pf2_xml_recognizer.dfy` | forthgraph byte parser | **VERIFIED** (run 7, 12/0) |
| PF-3 `dfy/pf3_counted_dedupe.dfy` | forthgraph dedupe | **VERIFIED** (run 7, 5/0) |
| PM-1 `dfy/pm1_census_semantics.dfy` | meshgraph census | **VERIFIED** (run 7, 6/0; instrument-source fidelity gap labeled for the Q5 twin) |
| PR-1 `dfy/pr1_rubygraph_seams.dfy` | rubygraph (split_buckets, churn-free, FK) | **VERIFIED** (run 10, 12/0) |
| PL-1 `dfy/pl1_serving_contracts.dfy` | luagraph (PARKED) | **VERIFIED** (run 3, 4/0) |
| PP-1 `dfy/pp1_traversal_fixpoint.dfy` | prologgraph (PARKED) | **VERIFIED** (run 9, 10/0; deferred obligations recorded: Walk==CteFix, n-rounds bound, Step trigger seam) |

**Q3/Q4 CLOSED GREEN on real pinned bytes** (jobs/pf23_run.sh, Dec 26
2026): the independent Python twin reproduced all four 2026 pins
(31110/76/633885/65360) with dupes 0 and divergence 0, staging shas
exact-matched to the register pins. 70 corrections across 10
verification runs are logged in corrections/corrections.md.

Supporting artifacts: `twin/pc0_verify.py` (independent Python verifier +
fault injection, Q1(b)), `twin/pf1_buf_to_n.py` (the PF-1 model twin),
`twin/pf_parse_runner.py` (independent Python implementation of the
loader capture contract, Q3/Q4); jobs `q1b_run.sh` (register
differential gate), `pf23_run.sh` (pinned-bytes parse gate), and
`rehearse_twins.sh` (the three harness self-tests in `tests/`:
synthetic-register build/tamper, BUF>N contract cases, and a
mini-MeSH fixture with known counts). The twin rehearsals are GREEN
(in-sandbox, Dec 26 2026); rehearsals are NOT verdicts - verdicts
need the real registers, the pinned staged bytes, and Dafny
verification (Mac; Dafny is absent from the agent sandbox, verified).

## Instrument posture (full sibling)

- `prereg/prereg-v1.md` - preregistered questions Q1-Q8, pinned
  acceptance criteria, FROZEN before the first run.
- `bin/register.rb` - the register instrument, ported from rubygraph's
  `bin/register.rb` (same ts/type/payload/prev/hash shape, GENESIS
  seed, recompute-verify; env `PROOFGRAPH_REGISTER`, default
  `register/proofgraph.jsonl`).
- `corrections/corrections.md` - the corrections log; corrections are
  NEW ENTRIES, never edits.

## Related

## Standing lessons (distilled from the 75 corrections)

Transferable dialect lessons from ten verification runs, for any
future Dafny referee work:

1. **ITE-free quantifiers**: never write `if A then X else Y` inside a
   quantifier; use the guard form. Both branches are always well-
   formed (the pf1 lesson).
2. **Trigger-carrying guards**: a comprehension whose guard has no term
   containing the bound variable WILL instantiate by luck - one run
   passes, the next fails on identical code. Name the membership test
   as a predicate that carries the variable (the pp1 Step lesson).
   The verifier's trigger warnings are diagnoses, not noise - and
   warnings FAIL clean builds.
3. **Parenthesize nested foralls**: an unparenthesized conjunction of
   foralls can silently nest one inside the other's body (the pp1 Dom
   misparse).
4. **Ghost boundaries**: a ghost predicate called from compiled code
   is a resolution error; ghost functions may not appear in compiled
   expressions. Decide ghost-ness at authoring (the pl1/pp1 lessons).
5. **Finiteness needs visible bounds**: keep the arithmetic bound in
   the comprehension guard even when a named predicate carries the
   trigger (the pr1 YearsRange lesson).
6. **Fixtures mirror the real corpus**: a fixture written from the
   author's memory inherits the author's mistakes; only the real
   corpus caught the singular-tag typo. Read the real structure from
   source (the pf twin lesson).
7. **Smokes assert contract consequences only**: ground pins
   (w1==2, |comprehension|==k) are behavior, not proofs - they cost
   three corrections in three smokes. The theorem lives in the lemma;
   the behavior lives in the twin.
8. **Cardinality steps are explicit**: when an invariant tracks
   |set|+1 against comprehension growth, assert the per-case singleton
   add; Z3 does not find it alone (the pr1 writes lesson). And
   pairwise-distinct preconditions beat pigeonhole derivations - Z3
   lacks the image bound.
9. **Never pin a live store to a static snapshot**: the P8 numbers are
   an anchor; the verdict is the differential (the Q5 lesson).
10. **Port the sibling's corrections**: lessons already banked in a
    sibling's ledger must be PORTED, not relearned - the mkdir_p
    lesson was forthgraph's correction 5 and got relearned anyway.

## Related

- meshgraph-ils, rubygraph, forthgraph: the production peers whose
  logic the models referee.
- The DOP schoolhouse / engineering doctrine: prereg, register,
  printed-not-assumed apply verbatim.
- Rubicon (ENDED Dec 25 2026): the Dafny author/verify/extract/wire
  precedent. dop-crud: the verified-core precedent (the Create==Update
  finding).
