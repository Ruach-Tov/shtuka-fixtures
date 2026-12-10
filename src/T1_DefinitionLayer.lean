/-
  T1_DefinitionLayer: the p-derivation exists and behaves.

  The absolute-shtuka program's atomic move is Buium's p-derivation
    δ_p(n) = (n - n^p) / p
  — "d/dp of an integer". This file pins the DEFINITION layer with
  decide-able instances: δ_p is well-defined on small literals (p
  divides n - n^p: Fermat's little theorem), and satisfies the twisted
  Leibniz laws that make it a derivation-like operator.

  No mathlib. No sorry. Everything `decide`/`rfl` on small numbers —
  ground truth a formalism must be CONSISTENT with, checkable in ms.

  Laws (for all a b, prime p):
    δ_p(a+b) = δ_p a + δ_p b - Σ_{0<i<p} (p choose i)/p · a^i b^(p-i)
    δ_p(ab)  = a^p·δ_p b + b^p·δ_p a + p·δ_p a·δ_p b
-/

namespace ShtukaFixtures.T1

/-- Fermat quotient numerator: n - n^p. δ_p is this divided by p. -/
def fermatNum (p n : Int) : Int := n - n ^ (p.toNat)

/-- δ_p for p=2,3,5 on literals (integer division is EXACT here —
    the decide-instances below certify divisibility first). -/
def delta (p n : Int) : Int := fermatNum p n / p

-- ── Well-definedness: p ∣ n - n^p (Fermat's little theorem instances) ──
example : (2 : Int) ∣ fermatNum 2 7 := by decide
example : (3 : Int) ∣ fermatNum 3 7 := by decide
example : (5 : Int) ∣ fermatNum 5 7 := by decide
example : (3 : Int) ∣ fermatNum 3 (-4) := by decide
example : (5 : Int) ∣ fermatNum 5 12 := by decide
-- p must be prime: 4 fails (witness that primality is doing work):
example : ¬ ((4 : Int) ∣ fermatNum 4 2) := by decide

-- ── Values (ground truth for any formalism's δ_p) ──
example : delta 2 3 = -3 := by decide     -- (3 - 9)/2
example : delta 3 2 = -2 := by decide     -- (2 - 8)/3
example : delta 5 2 = -6 := by decide     -- (2 - 32)/5
example : delta 2 0 = 0 := by decide
example : delta 2 1 = 0 := by decide      -- δ_p kills 0 and 1
example : delta 3 1 = 0 := by decide

-- ── Twisted Leibniz: δ_p(ab) = a^p δ_p b + b^p δ_p a + p δ_p a δ_p b ──
def leibnizRHS (p a b : Int) : Int :=
  a ^ p.toNat * delta p b + b ^ p.toNat * delta p a
    + p * delta p a * delta p b

example : delta 2 (3 * 5) = leibnizRHS 2 3 5 := by decide
example : delta 3 (2 * 7) = leibnizRHS 3 2 7 := by decide
example : delta 2 (4 * 6) = leibnizRHS 2 4 6 := by decide
example : delta 5 (2 * 3) = leibnizRHS 5 2 3 := by decide

-- ── Twisted additivity: δ_p(a+b) = δ_p a + δ_p b - C_p(a,b)
--    where C_2(a,b) = a·b (the single middle binomial term /2) ──
example : delta 2 (3 + 5) = delta 2 3 + delta 2 5 - 3 * 5 := by decide
example : delta 2 (7 + 2) = delta 2 7 + delta 2 2 - 7 * 2 := by decide
-- C_3(a,b) = a²b + ab² ((3 choose 1)/3 = (3 choose 2)/3 = 1):
example : delta 3 (2 + 3) = delta 3 2 + delta 3 3 - (2^2*3 + 2*3^2) := by decide

end ShtukaFixtures.T1
