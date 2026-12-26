# proofgraph prereg v1 (FROZEN at first register append; drafts until then)

Pins:
- Dafny: Homebrew install on the M1 MacBook Pro (m1 toolchain, confirmed
  2026-12-11; Rubicon pinned 4.11.0 - record `dafny --version` at the
  first verify run, the KU1-style pin).
- Register instrument: `bin/register.rb` ported byte-for-byte in logic
  from rubygraph v1.2 (env `PROOFGRAPH_REGISTER`, default
  `register/proofgraph.jsonl`; GENESIS seed; hash rule SHA256 over
  canonical JSON of ts/type/payload/prev).
- Oracle pins for differential runs:
  - MeSH 2026: descriptors 31,110 / qualifiers 76 / tree leaves 65,360 /
    adjacency 633,885; staged source sha256 desc2026.gz ccd4d0d3...,
    qual2026.xml 5b4ca9ca... (rubygraph register, the standing pins).
  - Registers: rubygraph 31 entries, forthgraph 10 entries (verified
    machine-independently at migration, Dec 26 2026).
  - meshgraph P8 census (provenance-scoped): works 26,217 /
    authors 132,767 / mesh_edges 215,123 / abstracts 17,925
    (qual_edges within +3; the honest wedge stays recorded).

## Preregistered questions (verdicts only from runs; no verdict without
a run, no run without a prereg)

- **Q1 (PC-0, register chain)**: (a) `dafny verify dfy/pc0_register_chain.dfy`
  exits 0 errors, with the three lemmas GREEN: Verify-correspondence (the
  walking verifier matches the Valid predicate), AppendPreserves,
  Integrity (same-length valid chains with equal head hashes are equal,
  i.e. tampering is detectable). (b) The extracted Python twin's verify
  agrees with each live register's `register.rb verify` on the REAL
  register files: rubygraph expect [true, 31, "ok"], forthgraph expect
  [true, 10, "ok"]. Any disagreement is a finding, not a tuning knob.
- **Q2 (PF-1, BUF>N)**: the model proves termination, the 255-byte loud
  guard, and parse correctness for digit strings; twin differential vs
  the forthgraph word on the same inputs, including the guarded-abort
  class (non-digit input aborts loud, never runaway).
- **Q3 (PF-2, byte recognizer)**: the no-silent-skip theorem (every input
  byte is consumed and classified; record-anchored depth invariant);
  twin reproduces the four 2026 census pins EXACTLY over the staged
  desc2026/qual2026 bytes.
- **Q4 (PF-3, counted dedupe)**: seen-once semantics proven; twin agrees
  with the loader's counted dedupe (expect 0 dupes on the real corpus).
- **Q5 (PM-1, census semantics)**: the model (PMID_ namespace filter +
  provenance scoping via ^record("pubmed")) reproduces the P8 census
  via the yottadb binding path; twin diff vs `ops/census_mglive.py`
  on the live store.
- **Q6 (PR-1, rubygraph seams)**: split_buckets purity; churn-free
  re-run idempotence (second run writes zero rows) promoted from
  measured to proved; composite-FK parent-invariant lemma.
- **Q7 (PL-1, PARKED)**: the serving honesty contract (valid-before-query,
  honest-empty, 404, 405+Allow) is internally consistent (no contract
  reachable from which both a response class and its negation are
  provable). Awaits the luagraph ruling for any implementation target.
- **Q8 (PP-1, PARKED)**: traversal fixpoint equals the recursive-CTE
  answer set, with a termination proof. Awaits the prologgraph ruling.

## Known-unknowns (probe-chosen, never pre-decided)

- KU1: Dafny exact version on the Mac at first verify (pin from output).
- KU2: `dafny translate --target python` fidelity (string/JSON handling
  in extracted code; harness boundary must keep the twin's canonical
  string identical to Ruby's JSON.generate, else the diff lies).
- KU3: whether Integrity's injectivity axiom (SHA collision-free) is
  stated as an abstract assumption - it is, and must be labeled as the
  one place the proof rests on unproven external reality (SHA-256).
- KU4: guest access path for Q5 (ssh container, binding path per the
  census instrument ledger; never the MUMPS CLI until the EQUAL wall
  is understood).

## Register protocol

Genesis = the prereg freeze append pinning this file. Verdict appends
quote the module, the run command, and the printed evidence. Corrections
are new entries, never edits.
