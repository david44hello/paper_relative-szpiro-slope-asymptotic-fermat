# Relative height laws, Szpiro's discriminant slope and asymptotic Fermat — Lean 4

This folder proves in Lean 4 the numerical, algebraic and arithmetic steps of the paper's proofs, across all
seven main theorems: consequences of the assumed slope sandwich, the ruling-projection wall `A(n,q) = c_l ⇔ B_l = c_l`, the
seven-term cone and six-stationary-position arithmetic, the ratios in the exponent table for finite simple
groups of Lie type, the local Weierstrass bound of Lemma 4.1 for an actual minimal Weierstrass equation over a discrete
valuation ring, its summation into the factor `6 + ε`, the three endpoint contradictions of Theorem 5(3) given the families, the
uniform gap `1/42`, Hall's local bound, the removal of `Δ` for equal exponents, the Legendre and
`2`-isogenous curves, the golden-ratio unit solutions, and the moving-polynomial expansion and slope count.
Only Lean's three standard axioms are used. Statements with explicit premises prove implications and do not
establish those premises. The seven main theorems themselves rest on the relative Vojta inequality of
[Goe26a] over varying number fields and on further cited results, and are not formalized here.

What each result says, and what it takes as given: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean with `elan`, then run in this folder:

```bash
lake build && lake env lean PrintAxioms.lean
```

Each line printed by the last command reads `... depends on axioms: [propext, Classical.choice, Quot.sound]`
(four list only `propext` and `Quot.sound`, and one reads `does not depend on any axioms`).

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
