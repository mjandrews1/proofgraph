# proofgraph corrections log

Corrections are NEW ENTRIES, never edits. Each entry: number, date,
what was believed, what changed, the evidence.

- 1 (Dec 26 2026, dafny-verify-run1, pc0): AppendPreserves' requires
  LACKED Valid(xs) - my v1.1 "genesis fix" tightened the empty-chain
  case but dropped the precondition entirely, making the lemma FALSE
  (a non-valid prefix plus a correctly-linked entry would "prove"
  valid). The verifier caught it; self-review did not. Fix: requires
  Valid(xs) restored alongside the genesis-anchored linkage.
  Evidence: pc0 error at (99,0)/(98,15), the proposition that could
  not be proved was exactly the unconstrained prefix case.
- 2 (Dec 26 2026, dafny-verify-run1, pc0): bodyless-function
  quantified ensures raised termination errors; Dafny 4.11 wants
  {:axiom} on Canonical/SHA (which also suppresses the warning).
- 3 (Dec 26 2026, dafny-verify-run1, pc0): the Verify biconditional
  (ok <==> Valid) was too strong a shape for the loop; split into
  one-directional postconditions with an explicit !Valid(xs) witness
  assert on the mismatch return; prefix validity extracted to a
  SliceValid helper lemma (the bare in-situ asserts could not close).
- 4 (Dec 26 2026, dafny-verify-run1, pf1/pf2): \u escape sequences
  are not permitted with Unicode chars enabled (Dafny 4.11). The NUL
  literals replaced by non-digit sentinels ('#'/ ' '); semantics
  preserved because BUF>N and the recognizer only need "non-digit".
- 5 (Dec 26 2026, dafny-verify-run1, pf2): named tuple return type
  (c: char, known: bool) rejected; plain tuple (char, bool).
- 6 (Dec 26 2026, dafny-verify-run1, pf3): a METHOD CALL cannot
  appear in an ensures expression (PerValueCounts' var d, a :=
  CountedDedupe(qs) inside the ensures). Lemma rewritten; the
  aggregates live in the method's own postconditions.
- 7 (Dec 26 2026, dafny-verify-run1, pl1): `method` is a reserved
  word; the BadMethod field renamed to `verb`.
- 8 (Dec 26 2026, dafny-verify-run1, pm1): `set e.key | ...` map-style
  comprehension is not Dafny; the key-image lemma was ornamental and
  is cut, replaced by KindAdditive (additivity over disjoint kinds).
- 9 (Dec 26 2026, dafny-verify-run1, pp1): `set<int>{}` parse error;
  empty sets written as `{}` via map updates.
- 10 (Dec 26 2026, dafny-verify-run1, pr1): a predicate cannot have a
  declared return type; YearsRange is a ghost function.
- 11 (Dec 26 2026, dafny-verify-run1, pr1 smoke): `assert ok` after
  SplitBuckets was unprovable by construction - with abstract Count a
  single-year overflow is possible, so ok is genuinely undetermined;
  the smoke now asserts the SHAPE (cap respect) instead of ok itself.
  Lesson: smoke asserts must be consequences of the postcondition,
  not wishes about abstract inputs.
- 12 (Dec 26 2026, dafny-verify-run2, pm1): no trailing commas in
  Dafny set displays (the corpus display's last comma).
- 13 (Dec 26 2026, dafny-verify-run2, pp1): `set v | v in frontier ::
  Neighbors(v, ...)` is a map-comprehension yielding set<set<int>>;
  the union must be flattened: set w | exists v :: v in frontier &&
  w in Neighbors(v, ...).
- 14 (Dec 26 2026, dafny-verify-run2, pf2): plain tuples have no
  named members; access is .0/.1.
- 15 (Dec 26 2026, dafny-verify-run2, pf3): IN A LEMMA, CALLS ARE
  ALLOWED ONLY TO LEMMAS. CountedDedupe is now a lemma with
  out-parameters (ghost-only, which is all proofs need).
- 16 (Dec 26 2026, dafny-verify-run2, pf1): Dafny has no seq*int
  repetition operator; pad strings built by a recursive Rep function.
- 17 (Dec 26 2026, dafny-verify-run2, pr1): method calls in ensures
  expressions (the same class as correction 6, missed in round 1's
  own module). LoadOnce/InsertChild/DeleteParent converted to lemmas
  with out-parameters; ChurnFree/FkPreserved restated with pure
  ensures and the calls moved into bodies.
- 18 (Dec 26 2026, dafny-verify-run2, pr1): map update is m[k := v],
  not element assignment.
- 19 (Dec 26 2026, dafny-verify-run2, pc0): {:axiom} on a bodyless
  FUNCTION does not stop termination checking of its quantified
  ensures. The axioms restated as {:axiom} LEMMAS (CanonicalInjective,
  ShaInjective, ShaShape); functions are bare and bodyless.
- 20 (Dec 26 2026, dafny-verify-run2, pc0): Verify's invariant
  restated unconditionally (ok is true until the failing iteration,
  which returns immediately); !Valid proved by explicit contradiction;
  explicit Valid assert at the normal exit; SliceValid and
  AppendPreserves given per-branch goal asserts - the solver wanted
  the ensure's final form asserted in each case, not just the index
  equalities.
- RUN2 SCOREBOARD: pl1 GREEN (4 verified, 0 errors - the first fully
  verified module). pc0 7 verified/11 errors (all in the Valid/
  axiom plumbing, corrections 19-20); pf1 6 errors (correction 16);
  pf2 2 errors (correction 14); pf3 1 (correction 15); pm1 1
  (correction 12); pp1 1 (correction 13); pr1 10 (corrections
  17-18). Parse-error classes from run1 are GONE.
- 21 (Dec 26 2026, dafny-verify-run3, pf1/pf2): GHOST LEAKS - IsDigit
  (pf1) and DELIMS (pf2) were declared ghost and then used in
  compiled guards/bodies, ghosting whole loops (assignments to i/n
  then illegal). Both de-ghosted; model code stays compiled.
- 22 (Dec 26 2026, dafny-verify-run3, pp1): a comprehension must be
  BOUNDED for finiteness; `set w | exists v :: ...` cannot be bounded
  by the heuristics; add `0 <= w < n` to the guard.
- 23 (Dec 26 2026, dafny-verify-run3, pm1/pr1): a set comprehension
  SWALLOWS everything to its right; in `A * set e | ... == {}` the
  `== {}` became part of the guard. Every comprehension in an
  expression gets parentheses.
- 24 (Dec 26 2026, dafny-verify-run3, pf3): Z3 needed the seen-set ==
  image-of-qs chain asserted explicitly (both subset directions);
  cardinality bounds on index images cut from PerValueCounts (the
  provable core stated instead); the DupAt exists needed its seq
  literals witnessed (s3[0] == s3[2] asserted first).
- 25 (Dec 26 2026, dafny-verify-run3, pc0 - THE BIG DECODE): the
  if-then-else INSIDE Valid's quantifier was the recurring blocker -
  every Valid-instance proof failed (in SliceValid, Verify, the smoke,
  AppendPreserves). Valid restated ITE-free: GENESIS as a separate
  conjunct, the quantifier only chains k >= 1. Every instance is now
  a plain equation.
- 26 (Dec 26 2026, dafny-verify-run3, pc0 smoke): inequality via the
  injectivity axioms is PROOF BY CONTRADICTION (assume H equal, call
  the axioms, derive entry equality, contradict the known inequality),
  not a precondition-style lemma call.
- RUN3 SCOREBOARD: pl1 GREEN (4 verified, 0 errors, stable); pc0 6
  verified/10 errors (all Valid-instantiation + one inequality,
  corrections 25-26); pf1 5 (21); pf2 1 (21); pf3 8 (24); pm1 8
  (23); pp1 1 (22); pr1 4 (23).
- 27 (Dec 26 2026, dafny-verify-run4, pr1): a BODYLESS FUNCTION is
  ghost; `var n := Count(...)` in a compiled method ghost-tainted the
  whole method (assignments/returns under the ghost guard became
  illegal). SplitBuckets is a LEMMA with out-parameters.
- 28 (Dec 26 2026, dafny-verify-run4, pm1): a compiled function may
  not call ghost predicates; InFamily/InScope de-ghosted (they are
  pure and belong to the compiled model).
- 29 (Dec 26 2026, dafny-verify-run4, pf1 - REAL SPEC BUG): RunEnd's
  `requires d <= |buf|` allowed d == |buf|, where the function returns
  |buf| and violates its own `ensures <= |buf|-1`. Now requires
  d < |buf|; the recursion is safe because a digit at d < |buf|-1
  (the last byte is a non-digit).
- 30 (Dec 26 2026, dafny-verify-run4, pf1): FirstDigit cut - BufToN
  returns its own first-digit index d with the minimality properties
  as postconditions (the exists/255 reasoning was trigger-brittle);
  RunEndAllDigits lemma added (ValR's precondition service);
  RepLen/RepLast/RepAllSame lemmas make the smoke's pad arithmetic
  ground for Z3.
- 31 (Dec 26 2026, dafny-verify-run4, pf2): ReadTag's name pinned by
  PROPERTIES (delimiter at start+|name|, none before) instead of a
  slice against FindDelim, whose exists-witness Z3 would not produce
  inside the ensures.
- 32 (Dec 26 2026, dafny-verify-run4, pf2): ProcessLine restructured
  to while-true with direct returns; progress (np > pos) asserted
  explicitly - the done-flag exit could not carry the postconditions.
- 33 (Dec 26 2026, dafny-verify-run4, pf2 - REAL SPEC BUG): DepthStep's
  increment clause was unconditioned, so the depth==0 refusal branch
  would have had to return depth-1 = -1; conditioned on ok. Also
  EntityNameExact gained semi < |line| and per-part asserts.
- 34 (Dec 26 2026, dafny-verify-run4, pf2 smoke): the per-tag content
  asserts were over-assertions (method execution is not something
  postconditions know - the correction 11 class again); weakened to
  contract consequences, honestly noted.
- 35 (Dec 26 2026, dafny-verify-run4, pp1): map access requires DOMAIN
  facts; Dom predicate added and threaded through every requires
  (`adj[v]` without v in adj is the error class). RESTRUCTURED:
  the n-rounds stabilization bound and Walk==CteFix are DEFERRED
  obligations (both need set-cardinality lemmas) - the module carries
  the provable core: monotone expansion + StableFixpoint; my first
  CteStabilizes induction was itself flawed (the n <= k precondition
  cannot be maintained down the recursion) and was replaced before
  re-running. Smoke now asserts only GROUND function evaluations.
- RUN4 SCOREBOARD: pc0 GREEN (10 verified, 0 errors - correction 25's
  ITE decode confirmed); pl1 GREEN (4/0, stable); pf1 9 verified/9
  errors (27-30); pf2 7 verified/12 (31-34); pf3 2 parse (29-30's
  siblings); pm1 1 (28); pp1 16 (35); pr1 15 (27).
- 36 (Dec 26 2026, dafny-verify-run4, pf3): the ornamental
  `forall x | x in set s | s in qs :: ...` cut (comprehension-in-guard
  without parens again, and it proved nothing).
- 37 (Dec 26 2026, dafny-verify-run4, pf3): assign-such-that is
  `var j :| P` and needs an existence witness asserted first.
- 38 (Dec 26 2026, dafny-verify-run5, pf1): an ensures clause may only
  assume the REQUIRES for its own well-formedness - ValR and DigitVal
  TOTALIZED (the digit-run property became a theorem's hypothesis);
  Rep lemmas reordered so the length ensure precedes the indexing
  ensure.
- 39 (Dec 26 2026, dafny-verify-run5, pf2 - REAL SPEC BUG, mine): the
  name ENDS AT the first delimiter, so the char at pos+|name| IS a
  delimiter; v1.3's property asserted the opposite.
- 40 (Dec 26 2026, dafny-verify-run5, pf2): slicing identities
  asserted as an explicit chain (amp..semi, then +[semi], then the
  concat associativity).
- 41 (Dec 26 2026, dafny-verify-run5, pf2 smoke): method out-params
  are NOT pinned by contracts for concrete inputs (the correction 11
  class, THIRD appearance) - smoke thinned to contract consequences;
  behavior testing is the Python twin's job.
- 42 (Dec 26 2026, dafny-verify-run5, pf3): exists in an assert needs
  `::`, not `|`.
- 43-44 (Dec 26 2026, dafny-verify-run5, pp1): the domain fact is an
  explicit implication inside Dom's quantifier; the exists body
  carries v's bounds for well-formedness.
- 45 (Dec 26 2026, dafny-verify-run5, pp1 smoke): ground set
  equalities reached through membership facts both ways.
- 46-47 (Dec 26 2026, dafny-verify-run5, pm1): named comprehension
  locals + explicit membership foralls; no let-bindings in ensures;
  cardinality bars parenthesized.
- 48 (Dec 26 2026, dafny-verify-run5, pm1 smoke - REAL BUG, mine):
  the stub violated StubsExcluded's own precondition (PMID_9 not in
  the corpus); use the in-corpus stub, witness scope facts first.
- 49 (Dec 26 2026, dafny-verify-run5, pr1): the set-algebra step
  (a + (b-a) == b) asserted in CountMonotone.
- 50 (Dec 26 2026, dafny-verify-run5, pr1 - REAL SPEC BUG, mine):
  `!ok <==> lo == hi && overflow` was FALSE when a sub-range raised -
  the honest raise content is ok <==> NO single year overflows;
  coverage conditioned on ok; proof body given the case analysis.
- 51 (Dec 26 2026, dafny-verify-run5, pr1 - REAL SPEC BUG, mine):
  LoadOnce with DUPLICATE keys was false (later records overwrite
  earlier ones); distinct keys required (the pubmed batch is
  distinct-PMID); domain-closure ensure added.
- 52 (Dec 26 2026, dafny-verify-run5, pr1): the new-key write term
  had an ILL-FORMED map access (key !in store && store[key]).
- 53 (Dec 26 2026, dafny-verify-run5, pr1 smoke): the smoke batch had
  duplicate keys - violated correction 51's precondition on its first
  day.
- RUN5 SCOREBOARD: pf1 14 verified/11 (38); pf2 9 verified/8 (39-41);
  pf3 1 parse (42); pm1 2 verified/6 (46-48); pp1 7 verified/6
  (43-45); pr1 5 verified/9 (49-53). RUN5 found THREE more real spec
  bugs (39, 48, 50, 51 - four by the log's numbering) plus my own
  smoke bugs: the verifier is now auditing the auditor, which is the
  point of the exercise.
- 54 (Dec 26 2026, dafny-verify-run6, pr1 - REAL SPEC BUG, mine): the
  v1.2 rewrite DROPPED the non-batch qualifier from LoadOnce's
  preservation clause, making it FALSE for keys the batch changes;
  qualifier restored (preserve only keys outside the batch).
- 55 (Dec 26 2026, dafny-verify-run6, pr1): the exact writes count is
  now a LOOP INVARIANT (distinct keys let each record move exactly
  one term by one); DistinctKeys lemma added (cardinality
  pigeonhole - Z3 does this direction).
- 56 (Dec 26 2026, dafny-verify-run6, pr1): the concat index mapping
  asserted explicitly in the coverage forall; YearsRange(lo,hi)=={lo}
  witnessed in the single-year raise branch.
- 57 (Dec 26 2026, dafny-verify-run6, ALL smokes): the standing policy
  now ENFORCED - out-param pins and ground set-cardinality evals are
  BEHAVIOR, the Python twins' job (all green); every smoke thinned to
  contract consequences (pf1, pf3, pm1, pp1).
- 58 (Dec 26 2026, dafny-verify-run6, pp1): the Step comprehension
  carries NO TRIGGER (the verifier's own warning) so its ground
  membership facts are brittle; the CteFix expansion chain DID
  evaluate and is what the smoke keeps; the Step-evaluation seam
  joins the deferred obligations.
- 59 (Dec 26 2026, dafny-verify-run6, pm1): set-cardinality steps over
  datatype comprehensions cut (KindAdditive/ScopeComposition restated
  as the structural facts: disjointness + subsets); pf2's build
  failure was an INDENTATION WARNING as error - reformatted.
- RUN6 SCOREBOARD: pf2 12 verified/0 errors (GREEN modulo the
  reformat); pf1 18 verified/5 (smoke only); pf3 4 verified/5 (smoke
  only); pm1 3 verified/4; pp1 8 verified/5 (smoke only); pr1 9
  verified/8 (54-56). The tail is now: one real spec bug (54), real
  proof steps (55-56), and the smoke class (57-58).
- 60 (Dec 26 2026, dafny-verify-run7, pp1): the verifier's trigger
  warning WAS the diagnosis - Step's comprehension had no w-containing
  trigger term, so ground facts instantiated by luck (run6 passed,
  run7 failed on the same asserts). Membership test extracted to a
  named predicate NeighborsIn (carries w = stable trigger).
- 61 (Dec 26 2026, dafny-verify-run7, pp1): Dom's second forall was
  MISPARSING as nested inside the first's body (the indentation
  warning was a real misparse); explicit parentheses.
- 62 (Dec 26 2026, dafny-verify-run7, pr1): YearsRange's bare range
  comprehension had no trigger (warnings fail clean builds); the
  guard became the named predicate InRange (carries y).
- 63 (Dec 26 2026, dafny-verify-run7, pr1): the cardinality-distinct
  precondition became PAIRWISE-distinct (the DistinctKeys pigeonhole
  needed an image bound Z3 does not have; the pairwise form is the
  same fact for finite batches, directly instantiable); loop body
  gained the case facts (r.key's membership/value in store' are its
  originals); coverage witness asserts in the single-bucket branch.
- RUN7 SCOREBOARD (timestamped, fresh): pf1 19/0 GREEN, pf2 12/0
  GREEN, pf3 5/0 GREEN, pm1 6/0 GREEN - WITH pc0 and pl1, SEVEN OF
  EIGHT MODULES FULLY VERIFIED. Remaining: pp1 (parked, smoke-only
  brittleness, corrections 60-61) and pr1 (5 errors: coverage return,
  writes invariant, DistinctKeys failure, smoke precondition -
  corrections 62-63).
- 64 (Dec 26 2026, dafny-verify-run8, pp1): NeighborsIn was declared
  ghost and then called from the compiled Step function (the
  correction 21 class, my own repeat within the same fix); de-ghosted.
- 65 (Dec 26 2026, dafny-verify-run8, pr1): moving YearsRange's bound
  INTO the InRange predicate hid it from the finiteness heuristic;
  the guard now carries BOTH the arithmetic bound and the trigger term.
- RUN8 SCOREBOARD: pc0, pf1, pf2, pf3, pl1, pm1 ALL GREEN (regression
  remained - one-round self-inflicted fixes.
- 66 (Dec 26 2026, pf23 FIRST REAL-DATA RUN - the gate caught a REAL
  TWIN BUG): the MeSH container is AllowableQualifiersList (PLURAL
  Qualifiers; confirmed from rubygraph's loader source); the twin's
  path used the singular and matched NOTHING -> adjacency=0 with the
  other five counters EXACT. The fixture inherited my wrong tag, so
  the rehearsal could not catch it - LESSON: fixtures must mirror the
  REAL corpus structure (read from the corpus or a real loader), not
  the author's memory. Fixture corrected, rehearsal re-run GREEN
  in-sandbox with the real tag.
- 67 (Dec 26 2026, GENESIS append failure): register.rb's port lacked
  the mkdir_p of the register's own dirname - THE EXACT LESSON
  RECORDED AS FORTHGRAPH'S OWN CORRECTION 5, which the port failed to
  carry. FileUtils.mkdir_p added.
- 68 (Dec 26 2026, git add): my .gitignore listed twin/ - the twins
  are evidence CODE and were silently EXCLUDED from the first commit;
  .gitignore fixed (twin/ tracked, data/ ignored).
- pf23 RUN 1 STATE: staging shas EXACT vs the register pins
  (ccd4d0d3.../5b4ca9ca...), gunzip sha 449792ed..., census
  31110/76/65360 EXACT, dupes 0, divergence 0, adjacency 0 (the
  correction-66 bug). Re-run expected: 633,885 EXACT, RECONCILE GREEN.
- RUN9 + pf23 RE-RUN (Dec 26 2026): **pp1 GREEN (10 verified, 0
  errors) - SEVEN OF EIGHT MODULES VERIFIED. GENESIS REGISTERED**
  (append 932e6d7f..., verify [true, 1, "ok"]); commit bba9f25 (twins
  tracked, branch main). **pf23 RE-RUN GREEN ON REAL BYTES: CENSUS
  descriptor=31110 qualifier=76 adjacency=633885 tree_leaves=65360
  adjacency_dupes=0 qual_name_divergence=0, RECONCILE: GREEN** -
  Q3/Q4 CLOSED: the independent twin reproduces all four pins over
  the pinned corpus. Remaining: pr1 (2 errors: writes invariant, smoke
  pin) - corrections 69-70.
- 69 (Dec 26 2026, dafny-verify-run9, pr1): the writes-invariant's
  cardinality step (+1 matching the comprehension's growth) asserted
  explicitly per case, write and skip, both terms.
- 70 (Dec 26 2026, dafny-verify-run9, pr1 smoke): the ground pins
  (w1==2, w2==0) thinned per the standing correction-57 policy; the
  theorem lives in ChurnFree's proof, the behavior in the twins.
- 71 (Dec 26 2026, Q5 re-derivation, pm1 - REAL MODEL LAG, found by
  READING THE INSTRUMENT): the model's InScope used the PMID_ prefix
  filter - that is the INSTRUMENT'S OWN v3, superseded by v4's
  provenance-node scoping (^record("pubmed")), because ~1.05M COCI
  stubs share the PMID_ namespace. The model now scopes by corpus
  membership; the stub-exclusion property is now a THEOREM
  (ScopeExcludesAuthors/Mesh), not a filter.
- 72 (Dec 26 2026, Q5 re-derivation, pm1 - REAL SEMANTIC BUG): the
  model counted DISTINCT entities, but the instrument counts
  (work,author) PAIRS (a per-work subscript sum; an author under
  two works counts twice; 132,767 is a PAIR count). Model restated
  with AuthorPairs; PairsCoverDistincts states the honest relation
  (pairs never undercount distincts).
  Q5 INSTRUMENT FACTS (from source, data/census_mglive.py staged
  byte-identical): corpus = ^record("pubmed") subscripts; authors =
  per-work ^entity("work",w,"author") subscript sums; mesh_edges =
  (w,dui,ver) triples; qual = depth-4 leaves; abstracts = abstract
  traversals, same rule); gate staged (jobs/q5_run.sh).
- 73 (Dec 26 2026, dafny-verify-run11, pm1 smoke): the NEW smoke
  carried ground cardinality pins - the correction-57 class, THIRD
  offense, written hours after the policy was declared. Thinned to
  contract consequences; the author keeps the policy in view.
- 74 (Dec 26 2026, Q5 guest run attempt 1): root on the ils guest has
  no yottadb python module - the P8 instrument runs as the user/site
  where the binding is installed (discovery owed: store dir, home
  users, module location). Also: data/ is gitignored, so the staged
  instrument reference needs `git add -f data/census_mglive.py` to be
  tracked (the bulk staged registers stay ignored by design).
- 75 (Dec 26 2026, Q5 RUN - THE DIFFERENTIAL GREEN, MY PIN-GATE WAS
  WRONG): instrument and twin printed IDENTICAL censuses over the
  live store from OPPOSITE traversal orders
  (works=26237 authors=132911 mesh_edges=215270 qual_edges=130992
  abstracts=17925) - the Q5 semantic agreement is EXACT. My twin
  gated RED against the static P8 snapshot: the store is LIVE and
  grew since Dec 22 (+20 works, +144 authors, +147 mesh_edges,
  +124 quals - consistent with the engine's known refresh cadence;
  abstracts EXACT at 17,925). LESSON: never pin a live store to a
  static snapshot; the P8 numbers are the ANCHOR and the DIFFERENTIAL
  is the verdict. Twin gate made differential-aware; the pin gate
  removed.
- 76 (Dec 26 2026, run13 attempt): a block-level `ensures` on an if
  statement in WalkClosed was a PARSE ERROR ("lbrace expected") - the
  hint was redundant anyway (the lemma postcondition covers both
  branches); removed. Meta-lesson: the ledger's own editor mangled
  an unrelated line while logging this (caught by re-read, restored) -
  re-read after every edit, the doctrine applies to the instruments'
  author too.
- 77 (Dec 26 2026, run13 decode): THREE lessons in one run. (a) Z3
  owns NO cardinality monotonicity (|A| < |B| from A proper-subset B
  is NOT an axiom): build every cardinality comparison from DISJOINT
  DECOMPOSITIONS (uni == comp + frontier; comp-{x} == comp2 + rest)
  plus singleton-add; the bare subset asserts failed. (b) A function
  consumed as another's argument needs its bounds in its ENSURES
  (CteFix lacked `forall v | v in CteFix(...)` - Step's precondition
  on the fixpoint failed; added). (c) A smoke call whose PRECONDITION
  needs ground comprehension cardinality (WalkClosed({0},5,...)) is
  the correction-57 class - call the lemma that carries the bound
  internally (CteStableWithinN) instead. Element-wise proofs for
  comprehension equalities (the forall route) when the bare assert
  has no trigger.
- 78 (Dec 26 2026, run13 iterate 3): the triggerless-universe lesson.
  Bare `set v | 0 <= v < n` comprehensions WARN (no trigger for v) and
  set-difference vs comprehension are NOT equated by Z3 for the
  precondition (|Uni(n) - frontier| vs |set v|...| - one error, zero
  failing asserts, the classic silent-mismatch shape). FIX: name the
  universe as a RECURSIVE BUILDER (function Uni with |Uni(n)| == n
  and the bounds in its ensures, singleton-add construction) and state
  every complement as Uni(n) - frontier - the builder's membership
  carries its own trigger, the cardinality comes free, and no
  comprehension appears anywhere. Warnings fail clean builds; the
  builder pattern is the standing cure for triggerless universe sets.
- 79 (Dec 26 2026, run13 CLEAN - 18 verified, 0 errors, 0 warnings):
  the obligations are closed. Final lesson (iterate 4): a universe
  builder's membership must be BIDIRECTIONAL in the ensures - "every
  member is bounded" alone leaves four downstream errors ("every
  bounded node is a member" was the missing half). The full run13
  chain: parse errors (76), monotonicity-via-decomposition (77),
  the named-builder cure for triggerless comprehensions (78), the
  bidirectional universe (79). Walk==CteFix and CteStableWithinN now
  STAND; prologgraph's G3 has its foundation.
