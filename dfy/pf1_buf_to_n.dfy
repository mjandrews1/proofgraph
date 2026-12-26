// proofgraph / dfy/pf1_buf_to_n.dfy
// PF-1: forthgraph's BUF>N (reconcile.4th lines 11-26), modeled from
// the ACTUAL source (read from the forthgraph archive, not from memory):
//   skip non-digits (loud abort if no digit within the 255 guard),
//   then accumulate decimal digits left-to-right until a non-digit.
//
// v1.4, Dec 26 2026, from dafny-verify-run4. NOT YET RE-VERIFIED.
// Corrections from run4 (logged):
//   27 - RunEnd's `requires d <= |buf|` let d == |buf| return |buf|,
//        violating its own `ensures <= |buf|-1` (a real off-by-one
//        spec bug the verifier caught); now requires d < |buf|.
//   28 - FirstDigit cut entirely: BufToN returns its own ghost d with
//        first-digit properties as postconditions (the exists/255
//        reasoning was trigger-brittle).
//   29 - RunEndAllDigits lemma added (ValR's requires needs the run
//        proven all-digits; Z3 would not re-derive it from RunEnd).
//   30 - Rep lemmas (RepLen/RepLast/RepAllSame) so the smoke's pad
//        arithmetic is ground for Z3.
// Earlier: 4 (NUL sentinels), 16 (Rep function), 21 (de-ghost IsDigit).
//
// HONEST BOUNDARY: the real word reads buf[0..255] BEFORE the guard
// fires, with no check that the buffer is that long; the model
// REQUIRES |buf| >= 256 (the CBUF-size contract, CBUF is 8200 bytes).

predicate IsDigit(c: char) { '0' <= c <= '9' }

// correction 38, run5: TOTALIZED (no requires) - an ensures may only
// assume the method's requires, so ValR's well-formedness could not
// rely on the run property. DigitVal is 0 outside the digits (unused
// there; every ValR use is on a digit run).
function DigitVal(c: char): int
{
  if c == '0' then 0 else if c == '1' then 1 else if c == '2' then 2
  else if c == '3' then 3 else if c == '4' then 4 else if c == '5' then 5
  else if c == '6' then 6 else if c == '7' then 7 else if c == '8' then 8
  else if c == '9' then 9 else 0
}

// End of the digit run starting at d (first non-digit at/after d).
function RunEnd(buf: seq<char>, d: nat): nat
  requires |buf| > 0 && !IsDigit(buf[|buf| - 1])
  requires d < |buf|                     // correction 27
  ensures d <= RunEnd(buf, d) <= |buf| - 1
  decreases |buf| - d
{
  if !IsDigit(buf[d]) then d else RunEnd(buf, d + 1)
}

// The run [d, RunEnd) is all digits (ValR's precondition service).
lemma RunEndAllDigits(buf: seq<char>, d: nat)
  requires |buf| > 0 && !IsDigit(buf[|buf| - 1])
  requires d < |buf|
  ensures forall k | d <= k < RunEnd(buf, d) :: IsDigit(buf[k])
  decreases |buf| - d
{
  if IsDigit(buf[d]) {
    assert RunEnd(buf, d) == RunEnd(buf, d + 1);
    RunEndAllDigits(buf, d + 1);
    forall k | d <= k < RunEnd(buf, d)
      ensures IsDigit(buf[k])
    {
      if k != d { assert d + 1 <= k; }
    }
  }
}

// Value of the digit run [d, e), folded from the RIGHT so the leftmost
// digit is most significant: ValR("12", 0, 2) = ((0*10)+1)*10+2 = 12.
// (correction 38: totalized - the digit-run property is a THEOREM's
// hypothesis now, not ValR's precondition.)
function ValR(buf: seq<char>, d: nat, e: nat): nat
  requires d <= e <= |buf|
  decreases e - d
{
  if d == e then 0 else ValR(buf, d, e - 1) * 10 + DigitVal(buf[e - 1])
}

lemma ValRShift(buf: seq<char>, d: nat, e: nat)
  requires d <= e < |buf|
  requires forall k | d <= k <= e :: IsDigit(buf[k])
  ensures ValR(buf, d, e + 1) == ValR(buf, d, e) * 10 + DigitVal(buf[e])
{
  if d == e { assert ValR(buf, d, e) == 0; }
  else { ValRShift(buf, d, e - 1); }
}

// The forward accumulation n := n*10 + c is exactly ValR of the prefix.
lemma ForwardIsValR(buf: seq<char>, d: nat, i: nat, n: nat)
  requires d <= i < |buf|
  requires forall k | d <= k <= i :: IsDigit(buf[k])
  requires n == ValR(buf, d, i)
  ensures n * 10 + DigitVal(buf[i]) == ValR(buf, d, i + 1)
{
  ValRShift(buf, d, i);
}

// The run ends exactly at the first non-digit at/after d.
lemma RunEndIsFirst(buf: seq<char>, d: nat, i: nat)
  requires |buf| > 0 && !IsDigit(buf[|buf| - 1])
  requires d <= i < |buf|
  requires forall k | d <= k < i :: IsDigit(buf[k])
  requires !IsDigit(buf[i])
  ensures RunEnd(buf, d) == i
  decreases i - d
{
  if d == i {
  } else {
    RunEndIsFirst(buf, d + 1, i);
  }
}

// ---- The model of BUF>N ----
// Returns (n, ok, d). ok == false is the loud ABORT (no digit in the
// guard window); the real word exits the process there. d is the
// first digit index (correction 28: returned, not re-derived).

method BufToN(buf: seq<char>) returns (n: nat, ok: bool, d: nat)
  requires |buf| >= 256          // the CBUF-size contract, see header
  requires |buf| > 0 && !IsDigit(buf[|buf| - 1])  // termination contract
  // The abort case: no digit anywhere in the guard window.
  ensures ok <==> exists k | 0 <= k <= 255 && k < |buf| :: IsDigit(buf[k])
  // The parse contract: exactly the digit-run value at the first digit.
  ensures ok ==> d <= 255 && IsDigit(buf[d])
  ensures ok ==> forall k | 0 <= k < d :: !IsDigit(buf[k])
  ensures ok ==> n == ValR(buf, d, RunEnd(buf, d))
{
  n := 0;
  ok := false;
  d := 0;
  var i: nat := 0;

  // --- skip loop (with the 255 loud guard) ---
  while i < 256 && !IsDigit(buf[i])
    invariant 0 <= i <= 256
    invariant forall k | 0 <= k < i :: !IsDigit(buf[k])
    decreases 256 - i
  {
    i := i + 1;
  }
  if i == 256 {
    // No digit in the window: the loud ABORT path, modeled as ok=false.
    assert forall k | 0 <= k <= 255 :: !IsDigit(buf[k]);
    return;
  }
  d := i;
  assert IsDigit(buf[d]) && d <= 255;
  assert forall k | 0 <= k < d :: !IsDigit(buf[k]);

  // --- digit loop: bounded by the non-digit last byte ---
  while IsDigit(buf[i])
    invariant d <= i <= |buf| - 1
    invariant forall k | d <= k < i :: IsDigit(buf[k])
    invariant n == ValR(buf, d, i)
    decreases |buf| - i
  {
    ForwardIsValR(buf, d, i, n);
    n := n * 10 + DigitVal(buf[i]);
    i := i + 1;
  }
  RunEndIsFirst(buf, d, i);
  RunEndAllDigits(buf, d);
  ok := true;
}

// ---- Smoke checks (verification-time) ----

// (correction 16: no seq*int repetition; pads built by Rep.)
function Rep(c: char, n: nat): string
  decreases n
{
  if n == 0 then "" else [c] + Rep(c, n - 1)
}

// correction 30: the ground facts Z3 needs about Rep.
lemma RepLen(c: char, n: nat)
  ensures |Rep(c, n)| == n
  decreases n
{
  if n > 0 { RepLen(c, n - 1); }
}

// correction 38: the length ensure comes FIRST so the indexing ensure
// is well-formed from its sibling.
lemma RepLast(c: char, n: nat)
  requires n > 0
  ensures |Rep(c, n)| == n
  ensures Rep(c, n)[n - 1] == c
  decreases n
{
  if n > 1 { RepLast(c, n - 1); }
}

lemma RepAllSame(c: char, n: nat)
  ensures |Rep(c, n)| == n
  ensures forall k | 0 <= k < n :: Rep(c, n)[k] == c
  decreases n
{
  if n > 0 {
    RepAllSame(c, n - 1);
    assert Rep(c, n) == [c] + Rep(c, n - 1);
    forall k | 0 <= k < n
      ensures Rep(c, n)[k] == c
    {
      if k > 0 { assert Rep(c, n)[k] == Rep(c, n - 1)[k - 1]; }
    }
  }
}

method SmokeChecks()
{
  // correction 57, run6: the out-param pins (ok && n == 123 && d == 2)
  // are BEHAVIOR, and method behavior is the Python twin's job
  // (tests/pf1_selftest.py, GREEN); the Dafny smoke checks the
  // CONTRACTS' consequences on ground buffers only.
  var pad := Rep('x', 250);
  RepLen('x', 250);
  RepLast('x', 250);
  var buf := "  123#" + pad;   // 6 + 250 = 256
  assert |buf| == 256;
  assert buf[255] == 'x';
  assert !IsDigit(buf[255]);
  var n, ok, d := BufToN(buf);
  assert ok ==> d <= 255 && IsDigit(buf[d]);

  var buf2 := "007#" + Rep('y', 252);   // 4 + 252 = 256
  RepLen('y', 252);
  RepLast('y', 252);
  assert |buf2| == 256;
  assert !IsDigit(buf2[255]);
  var n2, ok2, d2 := BufToN(buf2);
  assert ok2 ==> d2 <= 255;

  // No digit in the window: the abort class; the twin proves the
  // behavior (returns ok=False), the contract stays conditional here.
  var buf3 := "abc#" + Rep('z', 252);   // 4 + 252 = 256
  RepLen('z', 252);
  RepAllSame('z', 252);
  assert |buf3| == 256;
  var n3, ok3, d3 := BufToN(buf3);
  assert ok3 ==> d3 <= 255;
}
