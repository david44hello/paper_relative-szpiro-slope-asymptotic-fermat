# What to read

This folder proves in Lean 4 the numerical, algebraic and arithmetic steps of the paper *Relative Height Laws
Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat*. Each result is listed with its place
in the paper in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). The statements are in `SzpiroFieldCosts/Paper/Statements.lean`;
the five definitions they use (`c_l`, `U_l(b)`, the Legendre curve, the `2`-isogenous curve and the leakage
shares) are in `SzpiroFieldCosts/Defs.lean`.

## What is proved

Every declaration in `Paper/Statements.lean` is proved. Only Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`) are used. Statements with explicit premises prove implications and do not
establish those premises.

- **Ordinary-support slopes (Theorem 1, §2.1).** The "in particular" values `A(n, n-1) = 1`, `A(n, n-2) = 3`,
  `A(4,1) = B_4 ∈ [5, 6]` and `A(5,1) = B_5 ∈ [7, 10]` from the sandwich (1.2) and (1.3); the weight count of
  the jet minors; the Riemann–Hurwitz bookkeeping of the lower bound; and the bound on `χ` and `d` in part (3).
- **Ruling projections (Theorem 2, §2.2).** The two forms of `U_l(b)` in (1.4), the closed forms of `U_4` and
  `U_5`, the cancellation of `h_Q` that gives `H ≤ U_l(b) S + e` (`e` the combined error terms), the wall `c_{l-1} + 2 < c_l`, `U_l(c_l) = c_l`
  and `U_l(b) < c_l` for `1 ≤ b < c_l`, the equivalence `A(n,q) = c_l ⇔ B_l = c_l` from (1.2) and (1.5), and the
  local loss with its extra saving at newly marked places.
- **Seven terms (Theorem 2(3), Appendix A).** The consequences of (A.1) on a counterexample, the coefficient
  pairs `(6,14), (3,12), (1,8), (0,5)` and the cone contradictions for support 3 through 7, the arithmetic
  consequences of (A.2), the split at `LT = 5t`, the height combination `H - (15/2) S ≤ -(9/4) M`, and
  `max(B_5, 15/2) ≤ B_6`.
- **Field costs (Theorem 3, §3.1, Appendix B).** The ratios of Table 2 (every classical ratio at most `3/8`;
  only `²B₂`, `²F₄`, `²G₂` above it, with `3/8 < 5/13 < 2/5 < 3/7`), the square-root/log estimate used in (3.1), the bound
  `Σ t_i^c ≪ (Π t_i)^c`, the Legendre bound `l^{ord_l N!} ≤ l^N`, the rank count excluding `A_{6N+6}`, the
  tower lower bound `(u_M + S)² E_M ≥ (u² + r) E / 6`, the failure of every exponent below `3/7` along the
  small Ree groups, the leakage shares, `|A₇| = 2520` and the absence of `PSL₂(q)` of that order, the
  symmetric-group estimates, the tower composition, the binomial and moment estimates of the ordered subset
  products, the concavity bound, the numerical inequality in (B.1), and `δ_M ≤ 3 δ_F`.
- **Compact-comparison obstructions (Theorem 4, Appendix C).** The Taylor-block bound `h(1:z) ≤ (9/2) h₀/k₀`
  and its quadratic-subfield consequence, the log-house bound and the `exp(390X)` wall, the identities of the
  quadratic family, and the lower bound `B ≥ 1 - 4/m₀ - Cξ`.
- **Relative Szpiro (Lemma 4.1, Theorem 5, §4.1, Appendix D.1).** Lemma 4.1 for an actual minimal Weierstrass
  equation over a discrete valuation ring of characteristic zero, at every finite place (with the error
  `4 ord 6` above `2` and `3`) and in arithmetic form; the bound for `j ∈ {0, 1728}`; the summation over finitely
  many places with the factor `6 + ε` at `η = ε/(36 + 5ε)`; the generic slope `3 + ε` given the half-penalty input (`b₀ = 1/2`); the three endpoint contradictions
  of Theorem 5(3) along families; the discriminants and `j`-invariants of the Legendre curve and of its
  `2`-isogenous curve; the principal-unit valuation `ord_l(U^{l^r} - 1) = r + 1`; the double root `m/(m-1)` of
  `X^m - T₀(X - 1)`; and the symmetry at `m = 2`.
- **Diophantine applications (Theorem 6, §4.2, Appendix D.2).** Hall's local bound and its assembly, the gap
  `1 - σ ≥ 1/42` (attained at `(2,3,7)`) and the absorption at `η = ε/(42 + 41ε)`, the removal of `Δ` for equal
  exponents, the torsion-free modular-curve slope `1/6` and the Belyi identity, the Legendre form, the doubling formula in
  the `u`-coordinate (with Lean's affine addition law) and its iteration, the unit solutions in `ℤ[φ]` with
  non-torsion ratios for exponents beyond every bound, the pairwise-gcd bracket, and the sharpness examples
  `z = √(2^p + 1)` and `2^p - (√(2^p - 1))² = 1`.
- **Moving polynomials and factorials (Theorem 7, §5, Appendix E).** The identity for `T⁵`, the expansion
  (5.1) of `T^N` in powers of a monic `x(T)` with monic top coefficient, the degree and congruence counts, the
  limiting weight `w ≥ d`, Chebyshev's bound, `N = o(log N!)`, the Brocard bound, the specialization of
  Appendix E(1), and the slope count `(d - 2) + d + 2(1 - d)/2 = d - 1` with the simultaneous sharpness test.

## What each implication takes as given

These are direct hypotheses of the Lean statements, for real numbers, natural numbers or algebraic data. Lean
proves that they imply the conclusion; it does not prove them. In [CLAIM_MAP.tsv](CLAIM_MAP.tsv), `PROVED` can be
an implication whose hypotheses include earlier estimates of this paper; `PROVED GIVEN` additionally names the
cited inputs among its hypotheses.

- **Cited results.** The relative three-marked line bound [Goe26a, Theorem 4] (in `thm5_transfer`,
  `thm5_absorb`, `thm6_2_absorb`); the conductor exponents of elliptic curves away from `6` (bad reduction:
  `f ≥ 1`; additive reduction: `f = 2`, resp. `f ≥ 2`) [Sil09] (in `lem4_1_local`, `lem4_1_local_weierstrass`,
  `thm5_exceptional_j`, `thm5_transfer`); the genus formula for modular curves [DS05] (in `thm6_4_modular`); the
  height lower bounds [AZ00], [Vou96] (in `thm6_2_delta_free`); and `B_5 ≤ B_6` [Goe26c, Theorem 7] (in
  `thm2_3_B6`).
- **The paper's own estimates.** Where a step of the paper combines estimates proved earlier in the paper
  (the sandwich (1.2), (1.3), (1.5), (2.3), (A.1), (A.2), (E.2), the product-formula bounds, the local
  minimality of a Weierstrass equation in `lem4_1_local`, the family properties in `thm5_3_walls`, Lemma 4.2
  in `thm6_2_delta_free`), those estimates are hypotheses of the Lean statement, named in its docstring.
- **Final scalar tests.** `thm7_1_limit` and `appE_sharp` start from the inequality obtained after dividing the
  height estimates along the family by the growing height; the passage from the heights to that inequality is
  not part of the statements.

## Where the Lean statements are explicit or general

- The symmetric-group estimates use explicit factors (`27`, `54`) under `n ≥ (m/9)⁹`, which holds when
  `n ≥ binom(m, 9)` and `m ≥ 36`, as in Appendix B.
- The small Ree groups enter through `m(T) = q³ + 1`, the minimal index of a proper subgroup, and the order
  `|T| = q³(q³ + 1)(q - 1)`; the Galois realizations are not part of the statement.
- The unit solutions are given both through the exponents `t` of Appendix D.2 and as units of the ring `ℤ[φ]`.
- Lemma 4.1 is stated for any discrete valuation ring with fraction field of characteristic zero, not only for
  places of number fields.

## What is not formalized

The seven main theorems are not formalized. They concern absolute logarithmic heights over varying number
fields, root discriminants, the field cost `Z(k)`, conductors and Faltings heights of elliptic curves, Galois
closures and their composition factors, and finite simple groups; they rest on the relative Vojta inequality
(1.11) of [Goe26a], on the classification of finite simple groups and on further cited results, which are not
formalized here. Where an implication above uses one of them, it appears as a direct hypothesis.

## How the release was checked

The checks below ran on a tree whose Lean sources, Lake files and comparator inputs are identical, by hash, to
this release's; only this guide, the claim map and the READMEs changed afterwards.

- We built the library from an empty project build directory with Lean and Mathlib 4.35.0, with the command in
  [README.md](README.md). All 91 statements matched the comparison targets. The axiom reports listed only the
  three standard Lean axioms or a subset of them: 86 results use `propext`, `Classical.choice` and `Quot.sound`,
  four use only `propext` and `Quot.sound`, and `appA_case2_pairs` uses none.
- Lean's kernel replayed the 12 modules containing declarations; the remaining module only imports other modules.
- The full library export contained all 376 requested declarations and 35,375 declaration records including
  dependencies. Seven checks of this export passed: Lean's default and paranoid kernels, Lean4Lean, the NanoDa
  bundled with `lake comparator`, NanoDa 0.4.32, con-leche and con-ron. The two NanoDa runs use versions of the
  same checker.
- Both standard and paranoid `lake comparator` checks passed on all 91 targets with standalone NanoDa 0.4.32
  selected as described in `../comparator/README.md`; the paranoid check also ran the bundled NanoDa. The
  comparison checks agreement with the stated Lean types; the hypotheses of each implication remain inputs.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
