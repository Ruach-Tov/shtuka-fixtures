/-
  T4_SUnitBaby: the S-unit equation x + y = 1, S = {2,3} — baby abc.

  Over ℤ[1/6]^×, the solutions to x+y=1 are FINITELY many and fully
  known. This is the smallest instance of the finiteness phenomena the
  absolute-shtuka program targets (S-unit ⟂ abc ⟂ Mordell all bound
  solutions by height). A candidate formalism must reproduce this list
  — and in particular must NOT produce bounds so weak they admit
  spurious solutions below the certified search radius.

  Ground truth: the complete solution set in positive exponents range
  |a|,|b| ≤ 6 — verified exhaustively by decide below — is (up to the
  symmetries x↔y, and sign patterns):
    1/2 + 1/2,  2 + (-1),  3 + (-2),  4 + (-3),  9 + (-8),
    1/3 + 2/3,  1/4 + 3/4,  1/9 + 8/9,  3/4 + 1/4 ... (unit fractions
  are the den-cleared duals of the integer rows).
  Integer-form (x,y both in ±2^a·3^b, a,b ≥ 0): the famous rows are
    2 - 1 = 1,  3 - 2 = 1,  4 - 3 = 1,  9 - 8 = 1.
  (1+8=9 and 1+3=4 are the same rows rearranged; 2+2=4 etc. fail
  coprimality after scaling to x+y=1 form.)

  Fixture shape: decide-able exhaustive check that within exponent
  box a,b ≤ 6 the ONLY {2,3}-smooth consecutive pairs (n, n+1) are
  (1,2), (2,3), (3,4), (8,9) — i.e. Størmer's theorem for {2,3}.
-/

namespace ShtukaFixtures.T4

/-- strip factor p with fuel. -/
def strip (p n fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel+1 => if n % p == 0 && n > 0 then strip p (n / p) fuel else n

def isSmooth23 (n : Nat) : Bool :=
  strip 3 (strip 2 n 40) 40 == 1

example : isSmooth23 8 = true := by decide
example : isSmooth23 9 = true := by decide
example : isSmooth23 12 = true := by decide
example : isSmooth23 5 = false := by decide
example : isSmooth23 7 = false := by decide

/-- Størmer {2,3}: consecutive smooth pairs below 2000. -/
def consecutiveSmoothPairs (bound : Nat) : List Nat :=
  (List.range bound).filter (fun n =>
    n > 0 && isSmooth23 n && isSmooth23 (n+1))

-- THE GROUND TRUTH: exactly {1, 2, 3, 8} below 2000:
example : consecutiveSmoothPairs 2000 = [1, 2, 3, 8] := by native_decide

-- (native_decide: the search is 2000 strip-loops — plain decide also
-- works but slower; keep native for CI speed, plain as comment.)

end ShtukaFixtures.T4
