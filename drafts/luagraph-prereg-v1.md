# luagraph prereg v1 (DRAFT, Dec 26 2026)

Status: RULED IN by Mark, Dec 26 2026 (the proofgraph register records
the ruling). This draft stages in proofgraph/drafts/ until the
luagraph repo exists; MOVE IT THERE UNCHANGED at genesis, then freeze.

## What luagraph is

The fourth graph product and service, a peer to meshgraph-ils,
rubygraph, and forthgraph: the same S1-S5 slice (staging, load, serve,
census, register) over the same 2026 pins, built in ONE stack:
Lua 5.4 + SQLite. The standing reference implementations are
rubygraph (Ruby+SQLite) and forthgraph (pForth+SQLite); luagraph is
the Lua seat of the estate.

## Preregistered questions (L1-L6)

- L1: Can the Lua stack reproduce the register chain? (The pc0
  contract is proved: ts/type/payload/prev/hash, GENESIS seed,
  recompute-verify. The proofgraph referee's PL-1 module holds the
  serving contract; PC-0 holds the chain.)
- L2: Can the Lua stack load the 2026 corpus with the four EXACT
  pins (31110 / 76 / 65360 / 633885, dupes 0, divergence 0)?
- L3: Serving parity per the proved PL-1 contract: loopback binding,
  method allowlist, atomic per-request counter.
- L4: Census semantics: the pm1 v1.2 rule (provenance-node scoping,
  PAIR author counts, triple mesh edges, abstract intersection) - the
  same census as the instrument and the proofgraph twin.
- L5: Register integrity: the chain verifies, and an independent twin
  (proofgraph's twin/pc0_verify.py) catches injected faults.
- L6: The seam log: every place Lua's semantics differ from Ruby's
  or pForth's is a register entry, never a silent divergence.

## Pins (2026, the estate's standing set)

desc2026.gz sha256 ccd4d0d33bebfd4c836a59e7dd0c635b1d4e20c4f5a6a
bc55e2eb0ba4c8716dd; qual2026.xml sha256 5b4ca9ca9bd8019113e77132eb
f7a16f915213c3e9d32a784defd96900a955dd; census 31110/76/65360/
633885, dupes 0, divergence 0. Staging shas print at load, never
assumed.

## Stack questions to answer by RUN, not by claim

- LuaSQLite binding choice (lsqlite3 vs ljsqlite3) and its transaction
  semantics vs Sequel's.
- Lua 5.4 integer semantics vs Ruby's numerics for the counters.
- The loopback serve: Lua's socket story vs Roda/pForth listeners.

Genesis sequence (when the repo exists): git init, prereg freeze
(register GENESIS append), register.rb port (WITH mkdir_p - standing
lesson 10), then S1.
