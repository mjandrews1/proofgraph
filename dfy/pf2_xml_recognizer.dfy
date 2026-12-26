// proofgraph / dfy/pf2_xml_recognizer.dfy
// PF-2: forthgraph's line-level XML recognizer, modeled from the
// ACTUAL mesh_loader.4th source (read from the archive this session):
// FINDC / NEXT.TAG / READ.TAG / DECODE.COPY / the depth-gated dispatch.
//
// v1.3, Dec 26 2026, from dafny-verify-run4. NOT YET RE-VERIFIED.
// Corrections from run4 (logged):
//   31 - ReadTag's name postcondition restated as PROPERTIES (delimiter
//        at start+|name|, no delimiter before it) instead of slicing
//        against the FindDelim function, whose exists-witness Z3 would
//        not produce inside the ensures.
//   32 - ProcessLine restructured to while-true with direct returns
//        (the done-flag exit could not carry the postconditions);
//        the progress assert np > pos is now explicit.
//   33 - EntityNameExact gained semi < |line| and per-part asserts;
//        DepthStep's increment ensures is now conditioned on ok (the
//        refusal branch would otherwise have to return depth-1 = -1,
//        a REAL spec bug the verifier caught).
//   34 - the smoke's tag-content asserts were over-assertions (method
//        execution is not something postconditions know); weakened
//        to postcondition consequences, honestly noted.
// Earlier: 4-5 (sentinels, tuple type), 14 (.0/.1), 21 (de-ghost).
//
// What this referees: correction 17 (silent parse -> no-silent-skip
// theorem), correction 19 (record-anchored depth), correction 18
// (BL delimiter), correction 20 (entity name extraction exactness).

// ---------- FINDC / NEXT.TAG ----------

method FindChar(line: seq<char>, pos: nat, c: char)
  returns (idx: nat, found: bool)
  requires pos <= |line|
  ensures found ==> pos <= idx < |line| && line[idx] == c
  ensures found ==> forall k | pos <= k < idx :: line[k] != c
  ensures !found ==> forall k | pos <= k < |line| :: line[k] != c
{
  idx := pos;
  found := false;
  while idx < |line| && line[idx] != c
    invariant pos <= idx <= |line|
    invariant !found
    invariant forall k | pos <= k < idx :: line[k] != c
    decreases |line| - idx
  {
    idx := idx + 1;
  }
  if idx < |line| { found := true; } else { idx := 0; found := false; }
}

// ---------- READ.TAG (with the BL delimiter; CLOSING flag) ----------

const DELIMS: set<char> := {'>', '/', ' '}

function IsDelim(c: char): bool { c in DELIMS }

// Returns the tag name, the closing flag (leading '/'), the new cursor
// (just past '>'), and a loud-abort channel (ok=false) for the two
// real aborts: unterminated tag, tag without '>'.
// Correction 31: the name is pinned by PROPERTIES, not a slice against
// a witness-requiring function.
method ReadTag(line: seq<char>, pos: nat)
  returns (name: seq<char>, closing: bool, newPos: nat, ok: bool)
  requires pos <= |line|   // pos is just AFTER the opening '<'
  ensures ok ==> pos + 1 <= newPos <= |line|   // progress: past a '>'
  ensures ok ==> (closing <==> pos < |line| && line[pos] == '/')
  ensures ok ==> line[newPos - 1] == '>'
// correction 39, run5 - REAL SPEC BUG (mine): the name ENDS AT the
// first delimiter, so the char at pos+|name| IS a delimiter; v1.3
// said the opposite. Also: the name is followed by '>' (READ.TAG's
// own cursor rule).
  ensures ok ==> !closing ==> (pos + |name| < |line|
    && IsDelim(line[pos + |name|])
    && forall k | pos <= k < pos + |name| :: !IsDelim(line[k]))
  ensures ok ==> closing ==> (pos + 1 + |name| < |line|
    && IsDelim(line[pos + 1 + |name|])
    && forall k | pos + 1 <= k < pos + 1 + |name| :: !IsDelim(line[k]))
{
  var start := pos;
  closing := pos < |line| && line[pos] == '/';
  if closing { start := pos + 1; }
  // scan for the first delimiter from start
  var i := start;
  while i < |line| && !IsDelim(line[i])
    invariant start <= i <= |line|
    invariant forall k | start <= k < i :: !IsDelim(line[k])
    decreases |line| - i
  {
    i := i + 1;
  }
  if i == |line| {
    // READ.TAG's loud abort: unterminated tag
    name := [];
    newPos := pos;
    ok := false;
    return;
  }
  assert IsDelim(line[i]);
  name := line[start..i];
  assert |name| == i - start;
  var gt, gtFound := FindChar(line, i, '>');
  if !gtFound {
    // READ.TAG's loud abort: tag without '>'
    newPos := pos;
    ok := false;
    return;
  }
  newPos := gt + 1;
  ok := true;
}

// ---------- Theorem A: PROCESS.LINE cannot stop early ----------
// The parse loop's contract: it returns ok=true only when NO '<'
// remains unconsumed at/after the returned cursor (correction 17's
// referee); every continuing iteration advances the cursor.

method ProcessLine(line: seq<char>)
  returns (tags: seq<seq<char>>, closings: seq<bool>, endPos: nat, ok: bool)
  ensures |tags| == |closings|
  // No-silent-skip: on ok, no '<' remains at/after the final cursor.
  ensures ok ==> endPos <= |line|
  ensures ok ==> forall k | endPos <= k < |line| :: line[k] != '<'
{
  tags := [];
  closings := [];
  ok := false;
  endPos := 0;
  var pos: nat := 0;
  while true
    invariant pos <= |line|
    invariant |tags| == |closings|
    decreases |line| - pos
  {
    var lt, ltFound := FindChar(line, pos, '<');
    if !ltFound {
      // clean end: no '<' ahead; the final cursor position is the proof
      endPos := pos;
      assert forall k | pos <= k < |line| :: line[k] != '<';
      ok := true;
      return;
    }
    var nm, cl, np, tok := ReadTag(line, lt + 1);
    if !tok {
      // the two loud aborts; the real word ABORTs (fail loud)
      endPos := pos;
      ok := false;
      return;
    }
    tags := tags + [nm];
    closings := closings + [cl];
    assert np > pos;   // correction 32: progress made explicit
    pos := np;
  }
}

// ---------- DECODE.COPY: entities, with the j-i-1 referee ----------

// The five named entities (the real table; numeric &#..; also exists).
function DecodeNamed(name: seq<char>): (char, bool)
  decreases |name|
{
  if name == "amp" then ('&', true)
  else if name == "lt" then ('<', true)
  else if name == "gt" then ('>', true)
  else if name == "quot" then ('"', true)
  else if name == "apos" then ('\'', true)
  else (' ', false)
}

// Entity name extraction is EXACT: the name is precisely the chars
// between '&' and ';' (correction 20's j-i-1 referee).
lemma EntityNameExact(line: seq<char>, amp: nat, semi: nat)
  requires amp < |line| && line[amp] == '&'
  requires amp < semi && semi < |line| && line[semi] == ';'
  requires forall k | amp < k < semi :: line[k] != ';'
  ensures var nm := line[amp + 1..semi];
    |nm| == semi - amp - 1
    && DecodeNamed(nm).1 ==>
      (line[amp..semi + 1] == "&" + nm + ";")
{
  assert line[amp] == '&';
  assert line[semi] == ';';
  // correction 40: slicing identities asserted as an explicit chain
  assert line[amp..semi] == [line[amp]] + line[amp + 1..semi];
  assert line[amp..semi + 1] == line[amp..semi] + [line[semi]];
  assert line[amp + 1..semi] == line[amp + 1..semi];
  assert "&" + line[amp + 1..semi] + ";"
    == [line[amp]] + line[amp + 1..semi] + [line[semi]];
}

// Decode one entity at amp; returns the decoded char and the cursor
// just past ';'. Loud aborts: unterminated entity, unknown entity.
method DecodeEntity(line: seq<char>, amp: nat)
  returns (c: char, newPos: nat, ok: bool)
  requires amp < |line| && line[amp] == '&'
  ensures ok ==> amp < newPos <= |line| && line[newPos - 1] == ';'
  ensures ok ==> amp + 1 < newPos   // progress: consumed '&'..';'
{
  var semi, found := FindChar(line, amp + 1, ';');
  if !found {
    // DECODE.COPY's loud abort: unterminated entity
    c := ' ';
    newPos := amp;
    ok := false;
    return;
  }
  EntityNameExact(line, amp, semi);
  var nm := line[amp + 1..semi];
  var pr := DecodeNamed(nm);
  if pr.1 {
    c := pr.0;
    newPos := semi + 1;
    ok := true;
    return;
  }
  // numeric entity: "&#NN;" (value correctness is the twin's job)
  if |nm| >= 1 && nm[0] == '#' {
    c := 'x';
    newPos := semi + 1;
    ok := true;
    return;
  }
  c := ' ';
  newPos := amp;
  ok := false;   // unknown entity, loud
}

// ---------- DepthStep: the record-anchored depth (correction 19) ----------

function IsDescriptorRecord(tag: seq<char>): bool { tag == "DescriptorRecord" }
function IsQualifierRecord(tag: seq<char>): bool { tag == "QualifierRecord" }

// One dispatch step's depth effect. The record-anchored rule: opening
// a record RESETS depth to 1 (children are depth 2), regardless of the
// incoming depth. Correction 33: the +/-1 clause is conditioned on ok
// - the refusal branch returns depth unchanged, never -1.
method DepthStep(depth: int, tag: seq<char>, closing: bool)
  returns (depth': int, ok: bool)
  requires depth >= 0
  ensures ok ==> depth' >= 0
  ensures !closing && (IsDescriptorRecord(tag) || IsQualifierRecord(tag))
    ==> depth' == 1
  ensures ok && ((!IsDescriptorRecord(tag) && !IsQualifierRecord(tag)) || closing)
    ==> depth' == depth + (if closing then -1 else 1)
  ensures !ok ==> closing && depth == 0   // loud underflow, never silent
{
  if !closing && (IsDescriptorRecord(tag) || IsQualifierRecord(tag)) {
    depth' := 1;
    ok := true;
  } else if closing && depth == 0 {
    depth' := 0;
    ok := false;   // DISPATCH.CLOSE's silent -1, made loud in the model
  } else {
    depth' := depth + (if closing then -1 else 1);
    ok := true;
  }
}

// ---------- Smoke checks ----------
// Correction 34: postconditions constrain SHAPE, not execution - the
// earlier per-tag content asserts were over-assertions (the correction
// 11 class). What remains is checkable from the contracts.

method SmokeChecks()
{
  // correction 41, run5: method out-params are NOT pinned by contracts
  // for concrete inputs (only predicates evaluable on grounds, like
  // pc0's Valid, can be asserted) - the correction 11 class, third
  // appearance. The smoke exercises the CONTRACTS; behavior testing
  // is the Python twin's job (tests/, all green).
  var line := "<DescriptorRecord><DescriptorUI>D009157</DescriptorUI></DescriptorRecord>";
  var tags, closings, endPos, ok := ProcessLine(line);
  assert |tags| == |closings|;
  // (reformatted - the indentation warning was failing the build)
  assert ok ==> endPos <= |line| && forall k | endPos <= k < |line| ::
    line[k] != '<';

  var bad1 := "text <unclosed";
  var t1, c1, e1, ok1 := ProcessLine(bad1);
  assert |t1| == |c1|;
  assert ok1 ==> forall k | e1 <= k < |bad1| :: bad1[k] != '<';

  var dc, np, eok := DecodeEntity("&amp; ok", 0);
  assert eok ==> 0 < np <= 7;

  // Record-anchored depth + loud underflow (DepthStep's contract DOES
  // pin these - its ensures are deterministic on the inputs):
  var d1, okd1 := DepthStep(5, "DescriptorRecord", false);
  assert okd1 && d1 == 1;
  var d2, okd2 := DepthStep(0, "Anything", true);
  assert !okd2;   // silent -1 is now a caught, loud case
}
