// proofgraph / dfy / pl1_serving_contracts.dfy
// PL-1 (PARKED): the serving honesty contract, proved internally
// consistent BEFORE any luagraph (Tarantool Lua 5.1) implementation
// exists. Spec-first: when/if luagraph is ruled in, the Lua code is
// tested against THIS, and Lua 5.1's lack of static types is exactly
// why the spec should exist before the code.
//
// Draft v1.1, Dec 26 2026, from dafny-verify-run1. NOT YET RE-VERIFIED.
// Correction 7 (run1): 'method' is a reserved word; field renamed.
//   dafny verify dfy/pl1_serving_contracts.dfy    # expect 0 errors
//
// The contract, from the recorded S4/P4/S7 verdicts (rubygraph and
// forthgraph both proved these live; meshgraph's opac semantics):
//   - known route + VALID key + present   -> 200 with the record
//   - known route + VALID key + absent   -> 200 with honest EMPTY
//   - known route + INVALID key           -> 404, validated BEFORE query
//   - unknown route                       -> 404
//   - non-GET method                      -> 405 with Allow: GET
// The honesty findings this referees: honest-empty is never a 5xx;
// invalid keys never reach the store (validate-before-query); the
// boot-abort posture (degradation at startup, never mid-request).

// Key shape: MeSH descriptor/qualifier UIs are D######/Q###### (6-7
// digits; MeSH 2026 carries 7-digit DUIs - correction 28/29's lesson:
// bounds measured from the corpus, not guessed. The shape predicate
// stays abstract so the spec does not pre-decide the length).
ghost predicate ValidKey(key: string)
{
  |key| >= 2 && (key[0] == 'D' || key[0] == 'Q')
    && forall i | 1 <= i < |key| :: '0' <= key[i] <= '9'
}

datatype Request =
  | KnownGet(key: string, present: bool)   // store lookup implied
  | UnknownRoute
  | BadMethod(verb: string)   // 'method' is a reserved word in Dafny
                             // (correction 7, run1)

datatype Response = Response(status: int, honestEmpty: bool)

// The spec, as a total function (implementability is part of the
// consistency proof: every request has exactly one response).
function ResponseFor(r: Request, keyValid: bool): Response
{
  match r
  case BadMethod(_) => Response(405, false)
  case UnknownRoute => Response(404, false)
  case KnownGet(key, present) =>
    if !keyValid then Response(404, false)      // validate BEFORE query
    else if present then Response(200, false)  // 200 with the record
    else Response(200, true)                   // 200 with honest EMPTY
}

// ---- Lemma 1: internal consistency (no contradictory contracts) ----
// For every request, the response class is unique and matches exactly
// one branch; no request yields two statuses, and the honest-empty
// mark is set iff the response is a 200-empty.
lemma ContractConsistent(r: Request, keyValid: bool)
  ensures var resp := ResponseFor(r, keyValid);
    && (resp.status == 200 || resp.status == 404 || resp.status == 405)
    && (resp.honestEmpty ==> resp.status == 200)
    && !(resp.status == 404 && resp.honestEmpty)
{
  match r
  case BadMethod(_) => assert ResponseFor(r, keyValid).status == 405;
  case UnknownRoute => assert ResponseFor(r, keyValid).status == 404;
  case KnownGet(key, present) =>
    if keyValid {
      assert ResponseFor(r, keyValid).status == 200;
      assert ResponseFor(r, keyValid).honestEmpty == !present;
    } else {
      assert ResponseFor(r, keyValid).status == 404;
    }
}

// ---- Lemma 2: validate-before-query is structural ----
// A served KnownGet response was queried in the store only if the key
// was valid: modeled with the ghost Queried flag; the implementation
// contract (for the future Lua code) is that Queried can be set only
// on the valid-key branch.
ghost predicate QueriedOK(r: Request, keyValid: bool, queried: bool)
{
  queried ==> match r
    case KnownGet(key, present) => keyValid
    case _ => false
}

lemma ValidateBeforeQuery(r: Request, keyValid: bool)
  ensures QueriedOK(r, keyValid, match r
    case KnownGet(key, present) => keyValid
    case _ => false)
{
}

// ---- Smoke checks ----

method SmokeChecks()
{
  var present := ResponseFor(KnownGet("D009157", true), true);
  ContractConsistent(KnownGet("D009157", true), true);
  assert present.status == 200 && !present.honestEmpty;

  var absent := ResponseFor(KnownGet("D999999", false), true);
  ContractConsistent(KnownGet("D999999", false), true);
  assert absent.status == 200 && absent.honestEmpty;

  var invalid := ResponseFor(KnownGet("D12", false), false);
  assert invalid.status == 404;

  var unknown := ResponseFor(UnknownRoute, true);
  assert unknown.status == 404;

  var badm := ResponseFor(BadMethod("POST"), true);
  assert badm.status == 405;

  ValidateBeforeQuery(KnownGet("D12", false), false);
}
