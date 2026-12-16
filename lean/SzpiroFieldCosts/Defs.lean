-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass

/-!
# Definitions for "Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock
Asymptotic Fermat"

The few named quantities the statements use. Everything else is written out in the statements
themselves.
-/

@[expose] public section

namespace SzpiroFieldCosts

/-- The Wronskian wall `c_l := binom(l, 2)` (Section 1.1, before Theorem 1). -/
def cWall (l : ℕ) : ℕ := l.choose 2

/-- The ruling-projection bound `U_l(b)` of (1.4), first form:
`U_l(b) = ((c - 1) b + c((l + 1) b - 1)) / (c - 2 + (l + 1) b)` with `c = c_l`. -/
noncomputable def Ul (l : ℕ) (b : ℝ) : ℝ :=
  (((cWall l : ℝ) - 1) * b + (cWall l : ℝ) * (((l : ℝ) + 1) * b - 1)) /
    ((cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b)

/-- The Legendre curve `y² = X(X - 1)(X - λ)` of Appendix D.1, as a Weierstrass curve
(`a₁ = a₃ = a₆ = 0`, `a₂ = -(1 + λ)`, `a₄ = λ`). -/
def legendreCurve {R : Type*} [CommRing R] (lam : R) : WeierstrassCurve R :=
  ⟨0, -(1 + lam), 0, lam, 0⟩

/-- The `2`-isogenous curve `y² = X³ + 2(1 + λ)X² + (1 - λ)²X` of Appendix D.1. -/
def isogenousCurve {R : Type*} [CommRing R] (lam : R) : WeierstrassCurve R :=
  ⟨0, 2 * (1 + lam), 0, (1 - lam) ^ 2, 0⟩

/-- The leakage share `σ_j = c_B (1/t + √H_j / Σ_i √H_i)` of Appendix B.1 (radical part),
for a finite index set `s` of the `t` radicals. -/
noncomputable def leakageShare {ι : Type*} (cB : ℝ) (s : Finset ι) (H : ι → ℝ) (j : ι) : ℝ :=
  cB * (1 / (s.card : ℝ) + Real.sqrt (H j) / ∑ i ∈ s, Real.sqrt (H i))

end SzpiroFieldCosts
