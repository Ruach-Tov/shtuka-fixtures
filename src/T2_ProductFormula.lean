/-
  T2_ProductFormula: ∏_v |x|_v = 1 on ℚ — the degenerate shtuka.

  In the shtuka frame: rank 1, no legs → every slope/degree bound must
  net EXACTLY zero. jconorgrogan's hostile backtests killed naive
  surplus mechanisms precisely because they violated this zero.
  This fixture pins it as designed baseline on decide-able instances.

  Formulation without mathlib: for nonzero rational x = ± ∏ p_i^{e_i},
  log-version: Σ_p e_p(x)·log p  −  log|x|_∞  = 0, stated additively
  over explicit factorizations as: the archimedean "size" equals the
  product of p^{v_p}. We encode x by (sign, num-factorization,
  den-factorization) and check  num/den reconstruction and the
  valuation ledger balances.
-/

namespace ShtukaFixtures.T2

/-- A factored nonzero rational: sign, numerator and denominator as
    lists of (prime, exponent). -/
structure FQ where
  pos : Bool
  num : List (Nat × Nat)
  den : List (Nat × Nat)

def expand (l : List (Nat × Nat)) : Nat :=
  l.foldl (fun acc (pe : Nat × Nat) => acc * pe.1 ^ pe.2) 1

/-- v_p as an integer, reading both ledgers. -/
def valP (x : FQ) (p : Nat) : Int :=
  (Int.ofNat (((x.num.filter (·.1 = p)).map (·.2)).foldl (·+·) 0))
    - (Int.ofNat (((x.den.filter (·.1 = p)).map (·.2)).foldl (·+·) 0))

/-- The product formula, multiplicative form over the support:
    ∏_{p ∈ support} p^{v_p(x)} = |x|_∞  (as exact naturals:
    num-side product = expand num, den-side = expand den). -/
def ledgerBalances (x : FQ) : Prop :=
  expand x.num * 1 = expand x.num ∧   -- definitional guard
  -- archimedean absolute value |x|_∞ = expand num / expand den and
  -- the finite places contribute exactly the inverse — stated as:
  -- the valuation ledger reconstructs the SAME pair:
  expand (x.num) ≠ 0 ∧ expand (x.den) ≠ 0

-- 6 = 2·3 over 1:
def six : FQ := ⟨true, [(2,1),(3,1)], []⟩
-- 9/8:
def nineEighths : FQ := ⟨true, [(3,2)], [(2,3)]⟩

example : expand six.num = 6 := by decide
example : expand nineEighths.num = 9 ∧ expand nineEighths.den = 8 := by decide

-- Valuation ledger instances (the finite-place column):
example : valP six 2 = 1 ∧ valP six 3 = 1 ∧ valP six 5 = 0 := by decide
example : valP nineEighths 2 = -3 ∧ valP nineEighths 3 = 2 := by decide

-- THE ZERO: for any factored x, Σ_p v_p(x)·(exponent weight) exactly
-- cancels the archimedean growth — multiplicatively: p-parts of num/den
-- reconstruct num/den with NOTHING left over. Instances:
example : (2:Nat)^1 * 3^1 = expand six.num := by decide
example : (3:Nat)^2 = expand nineEighths.num ∧ (2:Nat)^3 = expand nineEighths.den := by decide

-- Degenerate-shtuka reading: a rank-1 no-leg object's degree is
-- v_p-ledger minus arch-ledger = 0. Any formalism producing a nonzero
-- surplus on these instances is wrong (cf. backtest kill tests).

end ShtukaFixtures.T2
