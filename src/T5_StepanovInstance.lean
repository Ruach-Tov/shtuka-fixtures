/-
  T5_StepanovInstance: Hasse bound for y² = x³ − x over F_5 — decidable.

  |#E(F_p) − (p+1)| ≤ 2√p. For p=5: #E = points on y²=x³−x over F_5
  plus point at infinity; bound: |#E − 6| ≤ 4 (2√5 ≈ 4.47 → ≤ 4).

  The Frobenius-and-derivative proof (Stepanov) is the function-field
  shadow of the shtuka mechanism (Frobenius leg + derivation). The
  COUNT is decide-able ground truth; a formalism's instance machinery
  (cf. absolute-shtuka-backtest's stepanov_count) must agree.
-/

namespace ShtukaFixtures.T5

def onCurve (p x y : Nat) : Bool :=
  (y * y) % p == ((x * x * x + (p - 1) * x) % p)  -- x³ - x ≡ x³ + (p-1)x

def affinePoints (p : Nat) : Nat :=
  ((List.range p).map (fun x =>
    ((List.range p).filter (fun y => onCurve p x y)).length)).foldl (·+·) 0

/-- #E(F_5) = affine + 1 (point at infinity). -/
def curveOrder (p : Nat) : Nat := affinePoints p + 1

-- Ground truth: y²=x³−x over F_5 has 8 points (affine 7 + ∞):
example : curveOrder 5 = 8 := by decide
-- Hasse: |8 − 6| = 2 ≤ 4 = ⌊2√5⌋:
example : curveOrder 5 ≤ 6 + 4 ∧ 6 ≤ curveOrder 5 + 4 := by decide
-- And over F_7 (supersingular-adjacent check): count + bound:
example : curveOrder 7 = 8 := by decide
example : curveOrder 7 ≤ 8 + 5 ∧ 8 ≤ curveOrder 7 + 5 := by decide

end ShtukaFixtures.T5
