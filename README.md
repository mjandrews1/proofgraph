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
| PC-0 `dfy/pc0_register_chain.dfy` | all (register chain) | draft v1.1, not run |
| PF-1 `dfy/pf1_buf_to_n.dfy` | forthgraph BUF>N | draft v1.1, not run |
| PF-2 `dfy/pf2_xml_recognizer.dfy` | forthgraph byte parser | draft v1.1, not run |
| PF-3 `dfy/pf3_counted_dedupe.dfy` | forthgraph dedupe | draft v1, not run |
| PM-1 `dfy/pm1_census_semantics.dfy` | meshgraph census | draft v1, not run (fidelity gap labeled: instrument source is guest-only) |
| PR-1 `dfy/pr1_rubygraph_seams.dfy` | rubygraph (split_buckets, churn-free, FK) | draft v1, not run |
| PL-1 `dfy/pl1_serving_contracts.dfy` | luagraph (PARKED) | draft v1, not run |
| PP-1 `dfy/pp1_traversal_fixpoint.dfy` | prologgraph (PARKED) | draft v1 (roughest), not run |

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

- meshgraph-ils, rubygraph, forthgraph: the production peers whose
  logic the models referee.
- The DOP schoolhouse / engineering doctrine: prereg, register,
  printed-not-assumed apply verbatim.
- Rubicon (ENDED Dec 25 2026): the Dafny author/verify/extract/wire
  precedent. dop-crud: the verified-core precedent (the Create==Update
  finding).
