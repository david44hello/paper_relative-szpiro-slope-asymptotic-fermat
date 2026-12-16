-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import SzpiroFieldCosts.Proofs.Towers
public import SzpiroFieldCosts.Proofs.Actions
public import SzpiroFieldCosts.Proofs.Obstructions
public import SzpiroFieldCosts.Proofs.Groups
public import SzpiroFieldCosts.Proofs.Slopes
public import SzpiroFieldCosts.Proofs.Ruling
public import SzpiroFieldCosts.Proofs.Moving
public import SzpiroFieldCosts.Proofs.Endpoints
public import SzpiroFieldCosts.Proofs.Diophantine
public import SzpiroFieldCosts.Proofs.Szpiro
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Paper statements for "Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock
Asymptotic Fermat"

One declaration per formalized claim, named by the theorem, section or appendix of the paper and
citing its place in the paper.

The seven main theorems concern absolute logarithmic heights over varying number fields,
root discriminants, conductors and Faltings heights of elliptic curves, the field cost `Z(k)` and
the relative Vojta inequality (1.11) of [Goe26a], composition factors of Galois closures, and
finite simple groups. They rest on [Goe26a, Theorems 1-8], on the classification of finite simple
groups and on further cited results, and are not formalized here. The declarations below are the
numerical, algebraic and arithmetic steps of their proofs, each stated as printed and in the
generality the paper's argument allows. Where a step uses an input proved elsewhere (a geometric
estimate, a cited theorem, a local fact about elliptic curves), that input is an explicit
hypothesis of the statement, named in its docstring; Lean proves that the hypotheses imply the
conclusion and does not prove the hypotheses.
-/

public section

namespace SzpiroFieldCosts

open Polynomial

/-! ## I. Ordinary-support slopes and ruling projections (Theorems 1-2, Section 2, Appendix A) -/

/-- **Theorem 1(1), "In particular"**: from the sandwich (1.2)
`2l - 3 ≤ B_l ≤ A(n,q) ≤ c_l`, we get `A(n, n-1) = 1` (`l = 2`) and `A(n, n-2) = 3` (`l = 3`).
Here `B, A` stand for `B_l, A(n,q)`; the sandwich is the hypothesis. -/
theorem thm1_1_in_particular (l : ℕ) (B A : ℝ) (h1 : 2 * (l : ℝ) - 3 ≤ B) (h2 : B ≤ A)
    (h3 : A ≤ (cWall l : ℝ)) :
    (l = 2 → A = 1) ∧ (l = 3 → A = 3) :=
  thm1_1_in_particular_proof l B A h1 h2 h3

/-- **Theorem 1(2), "In particular" at `n = 4`**: from (1.3)
`A(4,1) = max(B_4, A(4,2))`, the sandwich `2·4 - 3 ≤ B_4 ≤ c_4` and `A(4,2) ≤ c_3`, we get
`A(4,1) = B_4 ∈ [5, 6]` (proof: `B_4 ≥ 5 > 3 = c_3`). -/
theorem thm1_2_n4 (B4 A41 A42 : ℝ) (hmax : A41 = max B4 A42) (hB : 2 * (4 : ℝ) - 3 ≤ B4)
    (hBc : B4 ≤ (cWall 4 : ℝ)) (hA42 : A42 ≤ (cWall 3 : ℝ)) :
    A41 = B4 ∧ 5 ≤ B4 ∧ B4 ≤ 6 :=
  thm1_2_n4_proof B4 A41 A42 hmax hB hBc hA42

/-- **Theorem 1(2), "In particular" at `n = 5`**: from `A(5,1) = max(B_5, A(5,2))`,
`2·5 - 3 ≤ B_5 ≤ c_5` and `A(5,2) ≤ c_4`, we get `A(5,1) = B_5 ∈ [7, 10]`
(proof: `B_5 ≥ 7 > 6 = c_4`). -/
theorem thm1_2_n5 (B5 A51 A52 : ℝ) (hmax : A51 = max B5 A52) (hB : 2 * (5 : ℝ) - 3 ≤ B5)
    (hBc : B5 ≤ (cWall 5 : ℝ)) (hA52 : A52 ≤ (cWall 4 : ℝ)) :
    A51 = B5 ∧ 7 ≤ B5 ∧ B5 ≤ 10 :=
  thm1_2_n5_proof B5 A51 A52 hmax hB hBc hA52

/-- **Proof of Theorem 1, the weight count**: with `t = n + 1 - r ≥ 1` constant
relations, `r ≥ p + 1` and order-`1` rank step `p ≤ j₁ ≤ r - 1`,
`min(t, j₁) + c_{r-j₁+1} - 1 ≤ min(t, p) + c_{r-p+1} - 1 ≤ c_{n-p+1}`.
Stated in natural numbers with the `- 1` moved to the other side. -/
theorem sec2_1_weight_count (n r p t j₁ : ℕ) (ht : t + r = n + 1) (ht1 : 1 ≤ t)
    (hrp : p + 1 ≤ r) (hj₁ : p ≤ j₁) (hj₁r : j₁ + 1 ≤ r) :
    min t j₁ + cWall (r - j₁ + 1) ≤ min t p + cWall (r - p + 1) ∧
      min t p + cWall (r - p + 1) ≤ cWall (n - p + 1) + 1 :=
  sec2_1_weight_count_proof n r p t j₁ ht ht1 hrp hj₁ hj₁r

/-- **Proof of Theorem 1, Riemann-Hurwitz bookkeeping**: for a ratio `f` of
degree `l_f` on a curve of genus `g`, `deg R_f = 2g - 2 + 2 l_f`; ramification above `{0, ∞}` has
degree `2 l_f - |A|`; so `deg R' = 2g - 2 + |A|` and `deg(R' + B - A) = 2g - 2 + |B| = χ`.
The Riemann-Hurwitz formula and the split of `R_f` are the hypotheses. -/
theorem sec2_1_riemann_hurwitz (g lf nA nB degRf degR' : ℤ)
    (hRH : degRf = 2 * g - 2 + 2 * lf) (hsplit : degRf = degR' + (2 * lf - nA)) :
    degR' = 2 * g - 2 + nA ∧ degR' + nB - nA = 2 * g - 2 + nB :=
  sec2_1_riemann_hurwitz_proof g lf nA nB degRf degR' hRH hsplit

/-- **Theorem 1(3), proof**: from `d ≤ (c_{n-1} + η/2)(χ + 2 l₀)` and
`d ≥ (c_{n-1} + η)χ`, both `χ` and `d` are bounded above in terms of `c_{n-1}, η, l₀` only.
The two inequalities are the hypotheses. -/
theorem thm1_3_bounded (c η l₀ χ d : ℝ) (hc : 0 ≤ c) (hη : 0 < η) (hl₀ : 0 ≤ l₀)
    (hup : d ≤ (c + η / 2) * (χ + 2 * l₀)) (hlow : (c + η) * χ ≤ d) :
    χ ≤ 2 * (2 * c + η) * l₀ / η ∧
      d ≤ (c + η / 2) * (2 * (2 * c + η) * l₀ / η + 2 * l₀) :=
  thm1_3_bounded_proof c η l₀ χ d hc hη hl₀ hup hlow

/-- **Theorem 2, (1.4)**: the two printed forms of `U_l(b)` agree. -/
theorem thm2_Ul_two_forms (l : ℕ) (b : ℝ)
    (hden : (cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b ≠ 0) :
    Ul l b = (cWall l : ℝ) - ((cWall l : ℝ) - 1) * ((cWall l : ℝ) - b) /
      ((cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b) :=
  thm2_Ul_two_forms_proof l b hden

/-- **Theorem 2(1)**: `U_4(B_4) = (35 B_4 - 6)/(5 B_4 + 4)` and
`U_5(B_5) = (69 B_5 - 10)/(6 B_5 + 8)`; also `U_5(7) = 473/50` (Appendix A.1). -/
theorem thm2_U4_U5 (b : ℝ) :
    Ul 4 b = (35 * b - 6) / (5 * b + 4) ∧ Ul 5 b = (69 * b - 10) / (6 * b + 8) ∧
      Ul 5 7 = 473 / 50 :=
  thm2_U4_U5_proof b

/-- **Proof of Theorem 2(1), cancelling `h_Q`**: adding `(c - 1)` times
`H ≤ bS + ((l+1)b - 1) h_Q + e₁` to `((l+1)b - 1)` times (2.3) `H + (c-1) h_Q ≤ cS + e₂`
gives `H ≤ U_l(b) S + e`, with `e` the same combination of the error terms divided by
`c - 2 + (l+1)b`. The two bounds are the hypotheses (`e₁, e₂` stand for the `o(H)` terms). -/
theorem thm2_cancel_hQ (l : ℕ) (b H S hQ e₁ e₂ : ℝ) (hl : 2 ≤ l) (hb : 1 ≤ b)
    (hK : H + ((cWall l : ℝ) - 1) * hQ ≤ (cWall l : ℝ) * S + e₂)
    (hσ : H ≤ b * S + (((l : ℝ) + 1) * b - 1) * hQ + e₁) :
    H ≤ Ul l b * S + (((cWall l : ℝ) - 1) * e₁ + (((l : ℝ) + 1) * b - 1) * e₂) /
      ((cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b) :=
  thm2_cancel_hQ_proof l b H S hQ e₁ e₂ hl hb hK hσ

/-- **Theorem 2(1) and Figure 2(a), the wall**: for `l ≥ 4`,
`c_{l-1} + 2 < c_l`, `U_l(c_l) = c_l`, and `U_l(b) < c_l` for every `1 ≤ b < c_l`. -/
theorem thm2_wall (l : ℕ) (hl : 4 ≤ l) :
    (cWall (l - 1) : ℝ) + 2 < cWall l ∧ Ul l (cWall l) = cWall l ∧
      ∀ b : ℝ, 1 ≤ b → b < cWall l → Ul l b < cWall l :=
  thm2_wall_proof l hl

/-- **Theorem 2(1), "so `A(n,q) = c_l` iff `B_l = c_l`"**: from
(1.5) `B_l ≤ A(n,q) ≤ max(c_{l-1} + 2, U_l(B_l))` and `2l - 3 ≤ B_l ≤ c_l`
(1.2). These bounds are the hypotheses. -/
theorem thm2_iff (l : ℕ) (hl : 4 ≤ l) (B A : ℝ) (hB1 : 2 * (l : ℝ) - 3 ≤ B)
    (hBc : B ≤ cWall l) (hBA : B ≤ A) (hA : A ≤ max ((cWall (l - 1) : ℝ) + 2) (Ul l B)) :
    A = cWall l ↔ B = cWall l :=
  thm2_iff_proof l hl B A hB1 hBc hBA hA

/-- **Proof of Theorem 2(1), the local loss**: the indices `j ∉ I` form a finite
type `ι` with at least two elements; `m j = ord y_j`, `u j = ord z_{Ij}`. Either some `y_j` is a
unit (`m j = 0`), or every `u j` is at least `a := min_j m j` (which the paper derives from the
relations `Σ_k y_k z_{J'k} = 0`; that alternative is the hypothesis). Then the local loss
`g = min_j (m_j + u_j)` is at most `Σ_j u_j`. -/
theorem sec2_2_local_loss {ι : Type*} [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    (m u : ι → ℕ)
    (hcase : (∃ j, m j = 0) ∨ (∀ j, Finset.univ.inf' Finset.univ_nonempty m ≤ u j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun j => m j + u j) ≤ ∑ j, u j :=
  sec2_2_local_loss_proof hcard m u hcase

/-- **Proof of Theorem 2(1), the extra saving at a newly marked place**: if every `y_j` is a unit
(`m j = 0` for all `j`) while `σ` is newly marked, the `u j` are not all equal (the hypothesis),
and then `g + 1 ≤ Σ_j u_j` for the local loss `g = min_j (m_j + u_j)`. -/
theorem sec2_2_local_gain {ι : Type*} [Fintype ι] [Nonempty ι] (m u : ι → ℕ)
    (hm : ∀ j, m j = 0) (hu : ∃ j j', u j ≠ u j') :
    Finset.univ.inf' Finset.univ_nonempty (fun j => m j + u j) + 1 ≤ ∑ j, u j :=
  sec2_2_local_gain_proof m u hm hu

/-- **Appendix A.1, (A.1) on a counterexample**: from
`H + 9 h_Q + h_J ≤ 10 S` and `S < H/9`, `9 h_Q + h_J < H/9`; with `h_J ≥ 0`, `h_Q < H/81`. -/
theorem appA_sevenK (H S hQ hJ : ℝ) (hK : H + 9 * hQ + hJ ≤ 10 * S) (hS : S < H / 9)
    (hJ0 : 0 ≤ hJ) :
    9 * hQ + hJ < H / 9 ∧ hQ < H / 81 :=
  appA_sevenK_proof H S hQ hJ hK hS hJ0

/-- **Appendix A.1, Case 2**: for `k₀ = 3, 4, 5, 6`, with `c = binom(7 - k₀, 2)`,
the pairs `(c, (c + 1)(k₀ - 1))` are `(6, 14), (3, 12), (1, 8), (0, 5)`. -/
theorem appA_case2_pairs :
    (cWall (7 - 3), (cWall (7 - 3) + 1) * (3 - 1)) = (6, 14) ∧
      (cWall (7 - 4), (cWall (7 - 4) + 1) * (4 - 1)) = (3, 12) ∧
      (cWall (7 - 5), (cWall (7 - 5) + 1) * (5 - 1)) = (1, 8) ∧
      (cWall (7 - 6), (cWall (7 - 6) + 1) * (6 - 1)) = (0, 5) :=
  appA_case2_pairs_proof

/-- **Appendix A.1, Case 2, the contradiction**: for each `3 ≤ k₀ ≤ 6`, a bound
`H ≤ c S + (c + 1)(k₀ - 1) h_Q` with `c = binom(7 - k₀, 2)`, `h_Q ≤ H/81`, `S < H/9` and
`H > 0` is impossible. (The paper's `o(H)` terms are absorbed by the strict inequality.) -/
theorem appA_case2_contra (k₀ : ℕ) (hk₀ : 3 ≤ k₀) (hk₀' : k₀ ≤ 6) (H S hQ : ℝ) (hH : 0 < H)
    (hS : S < H / 9) (hQb : hQ ≤ H / 81)
    (hbound : H ≤ (cWall (7 - k₀) : ℝ) * S +
      ((cWall (7 - k₀) : ℝ) + 1) * ((k₀ : ℝ) - 1) * hQ) :
    False :=
  appA_case2_contra_proof k₀ hk₀ hk₀' H S hQ hH hS hQb hbound

/-- **Appendix A.1, Case 3**: from `H ≤ 6(h_Q + h_{E₀})`, `J ≥ 4 E₀`
(`h_J ≥ 4 h_{E₀}`), `h_Q ≥ 0` and `9 h_Q + h_J < H/9`, `H > 0` is impossible. -/
theorem appA_case3 (H hQ hE₀ hJ : ℝ) (hH : 0 < H) (hQ0 : 0 ≤ hQ) (hJE : 4 * hE₀ ≤ hJ)
    (hbound : H ≤ 6 * (hQ + hE₀)) (hcounter : 9 * hQ + hJ < H / 9) : False :=
  appA_case3_proof H hQ hE₀ hJ hH hQ0 hJE hbound hcounter

/-- **Appendix A.2, (A.2)**: the logarithmic Vandermonde gain
`0 + 1 + 2 + 3 + 4 = 10`, the Wronskian degree `15 = c_6`, and
`2(d - L) + 10 r ≤ 15 χ ⇒ d ≤ (15/2) χ + L - 5 r`. -/
theorem appA_wronskian (d L r χ : ℝ) :
    (∑ i ∈ Finset.range 5, i) = 10 ∧ cWall 6 = 15 ∧
      (2 * (d - L) + 10 * r ≤ 15 * χ → d ≤ 15 / 2 * χ + L - 5 * r) :=
  appA_wronskian_proof d L r χ

/-- **Appendix A.2, (3) "Splitting at `L T = 5t`"**: `L T + t ≤ (3/2) M` for
`M = max(L T - t, 4t)` and `t ≥ 0`. -/
theorem appA_six_split (L T t : ℝ) (ht : 0 ≤ t) :
    L * T + t ≤ 3 / 2 * max (L * T - t) (4 * t) :=
  appA_six_split_proof L T t ht

/-- **Appendix A.2, (3) Height combination**: from
`S ≥ χ T + M - e`, (A.2) `d ≤ (15/2) χ + L - 5r`, `H ≤ d T + t`,
`e ≤ L T + t`, `e ≤ r T` and `M = max(L T - t, 4t)`, we get `H - (15/2) S ≤ -(9/4) M`, hence
`H ≤ (15/2) S`. These inequalities are the hypotheses (the `o(H)` terms are dropped). -/
theorem appA_six_combination (H S d χ L r T t e M : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hM : M = max (L * T - t) (4 * t)) (hS : χ * T + M - e ≤ S)
    (hd : d ≤ 15 / 2 * χ + L - 5 * r) (hH : H ≤ d * T + t) (he1 : e ≤ L * T + t)
    (he2 : e ≤ r * T) :
    H - 15 / 2 * S ≤ -(9 / 4) * M ∧ H ≤ 15 / 2 * S :=
  appA_six_combination_proof H S d χ L r T t e M hT hr ht hM hS hd hH he1 he2

/-- **Theorem 2(3) and Appendix A.1**: `B_6 ≥ 2·6 - 3 = 9`, so
`1/B_6 ≤ 1/9`, and with `B_5 ≤ B_6` ([Goe26c, Theorem 7], the hypothesis)
`max(B_5, 15/2) ≤ B_6`. -/
theorem thm2_3_B6 (B5 B6 : ℝ) (hB6 : 2 * (6 : ℝ) - 3 ≤ B6) (h56 : B5 ≤ B6) :
    max B5 (15 / 2) ≤ B6 ∧ 1 / B6 ≤ 1 / 9 :=
  thm2_3_B6_proof B5 B6 hB6 h56

/-! ## II. Group-theoretic field costs and obstructions (Theorems 3-4, Section 3, Appendices B-C) -/

/-- **Table 2, classical families**: the ratios `a/b` are at most
`1/3` (`PSL_n`, `n ≥ 2`), `3/8` (`PSU_n`, `n ≥ 3`), `3/10` (`PSp_{2l}`, `Ω_{2l+1}`, `l ≥ 2`)
and `3/14` (`PΩ^±_{2l}`, `l ≥ 4`), each maximum attained at the smallest parameter; every
classical ratio is at most `3/8`. -/
theorem tab2_classical :
    (∀ n : ℕ, 2 ≤ n → ((n : ℚ) - 1) / ((n : ℚ) ^ 2 - 1) ≤ 1 / 3) ∧
      (∀ n : ℕ, 3 ≤ n → (2 * (n : ℚ) - 3) / ((n : ℚ) ^ 2 - 1) ≤ 3 / 8) ∧
      (∀ l : ℕ, 2 ≤ l → (2 * (l : ℚ) - 1) / (2 * (l : ℚ) ^ 2 + l) ≤ 3 / 10) ∧
      (∀ l : ℕ, 4 ≤ l → (2 * (l : ℚ) - 2) / (2 * (l : ℚ) ^ 2 - l) ≤ 3 / 14) ∧
      ((2 : ℚ) - 1) / (2 ^ 2 - 1) = 1 / 3 ∧ (2 * (3 : ℚ) - 3) / (3 ^ 2 - 1) = 3 / 8 ∧
      (2 * (2 : ℚ) - 1) / (2 * 2 ^ 2 + 2) = 3 / 10 ∧
      (2 * (4 : ℚ) - 2) / (2 * 4 ^ 2 - 4) = 3 / 14 ∧
      (1 : ℚ) / 3 ≤ 3 / 8 ∧ (3 : ℚ) / 10 ≤ 3 / 8 ∧ (3 : ℚ) / 14 ≤ 3 / 8 :=
  tab2_classical_proof

/-- **Table 2, exceptional families**: `G₂, F₄, ³D₄` have ratios
`5/14, 15/52, 9/28` (maximum `5/14`); `E₆, ²E₆, E₇, E₈` have `16/78, 21/78, 27/133, 57/248`
(maximum `7/26`); `²B₂, ²G₂, ²F₄` have `2/5, 3/7, 10/26 = 5/13` (maximum `3/7`). Only
`²B₂, ²F₄, ²G₂` exceed `3/8`, and `3/8 < 5/13 < 2/5 < 3/7` gives the three exponents of
Theorem 3(1). -/
theorem tab2_exceptional :
    max ((5 : ℚ) / 14) (max (15 / 52) (9 / 28)) = 5 / 14 ∧
      max ((16 : ℚ) / 78) (max (21 / 78) (max (27 / 133) (57 / 248))) = 7 / 26 ∧
      max ((2 : ℚ) / 5) (max (3 / 7) (10 / 26)) = 3 / 7 ∧ (10 : ℚ) / 26 = 5 / 13 ∧
      (5 : ℚ) / 14 ≤ 3 / 8 ∧ (7 : ℚ) / 26 ≤ 3 / 8 ∧
      (3 : ℚ) / 8 < 5 / 13 ∧ (5 : ℚ) / 13 < 2 / 5 ∧ (2 : ℚ) / 5 < 3 / 7 :=
  tab2_exceptional_proof

/-- **Proof of Theorem 3(1), (3.1)**:
`max_{2 ≤ e ≤ a} √e / log e ≪ √a / log(2a)`. -/
theorem sec3_sqrt_log : ∃ K : ℝ, ∀ a e : ℝ, 2 ≤ e → e ≤ a →
    Real.sqrt e / Real.log e ≤ K * (Real.sqrt a / Real.log (2 * a)) :=
  sec3_sqrt_log_proof

/-- **Proof of Theorem 3(1)**: `Σ t_i^c ≪_c (Π t_i)^c` for `t_i ≥ 2` and fixed
`c > 0`, with a constant independent of the number of terms. -/
theorem sec3_sum_le_prod_pow (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, ∀ (s : Finset ℕ) (t : ℕ → ℝ),
    (∀ i ∈ s, 2 ≤ t i) → ∑ i ∈ s, t i ^ c ≤ K * (∏ i ∈ s, t i) ^ c :=
  sec3_sum_le_prod_pow_proof c hc

/-- **Proof of Theorem 3(1), bounded Lie rank**: the permutation quotient of the
monomial group has order at most `l^{ord_l(N!)} ≤ l^N` for a prime `l`. -/
theorem sec3_legendre (l N : ℕ) (hl : l.Prime) :
    l ^ padicValNat l N.factorial ≤ l ^ N :=
  sec3_legendre_proof l N hl

/-- **Proof of Theorem 3(1), no `A_{6N+6}` section**: at `a = 6N + 6`, the ranks
`⌊a/3⌋ = 2N + 2` and `⌊a/2⌋ - 1 = 3N + 2` both exceed `2N`. -/
theorem sec3_no_alt_section (N : ℕ) :
    2 * N < (6 * N + 6) / 3 ∧ 2 * N < (6 * N + 6) / 2 - 1 :=
  sec3_no_alt_section_proof N

/-- **Proof of Theorem 3(3), the tower lower bound**: if `r ≤ max(5, a)` and
`S ≥ √a` (`a ≥ 1` the largest non-prime-cyclic step), then `S² ≥ r` whenever `r > 5`. -/
theorem thm3_3_S_sq (a r S : ℝ) (ha : 1 ≤ a) (hr : r ≤ max 5 a) (hS : Real.sqrt a ≤ S) :
    5 < r → r ≤ S ^ 2 :=
  thm3_3_S_sq_proof a r S ha hr hS

/-- **Proof of Theorem 3(3), the tower lower bound**: with `u_M ≥ u ≥ 1`,
`E_M ≥ E ≥ 0`, `S ≥ 0`, `r ≥ 0` and `S² ≥ r` whenever `r > 5`,
`(u_M + S)² E_M ≥ (u² + r) E / 6`. -/
theorem thm3_3_lower (u uM S E EM r : ℝ) (hu : 1 ≤ u) (huM : u ≤ uM) (hE : 0 ≤ E)
    (hEM : E ≤ EM) (hS : 0 ≤ S) (hr0 : 0 ≤ r) (hSr : 5 < r → r ≤ S ^ 2) :
    (u ^ 2 + r) * E ≤ 6 * ((uM + S) ^ 2 * EM) :=
  thm3_3_lower_proof u uM S E EM r hu huM hE hEM hS hr0 hSr

/-- **Theorem 3(3), sharpness of `3/7`**: along the small Ree groups `²G₂(q)`,
`q = 3^{2k+1}`, with `m(T) = q³ + 1` and `|T| = q³(q³ + 1)(q - 1)`, no bound
`m(T) ≤ C |T|^β` with `β < 3/7` holds for all large `k`: it fails for arbitrarily large `k`.
(The Galois realizations of these groups are not part of the statement.) -/
theorem thm3_3_ree (β C : ℝ) (hβ : β < 3 / 7) (k₀ : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧ C * (((3 : ℝ) ^ (2 * k + 1)) ^ 3 * (((3 : ℝ) ^ (2 * k + 1)) ^ 3 + 1) *
      ((3 : ℝ) ^ (2 * k + 1) - 1)) ^ β < ((3 : ℝ) ^ (2 * k + 1)) ^ 3 + 1 :=
  thm3_3_ree_proof β C hβ k₀

/-- **Proof of Theorem 3(4), radical part**: the leakage shares
`σ_j = c_B (1/t + √H_j / Σ_i √H_i)` (the second term omitted when all `H_j = 0`, which is
what `leakageShare` gives) satisfy `Σ σ_j ≤ 2 c_B` and `Σ H_j / σ_j ≤ (Σ √H_j)² / c_B`. -/
theorem thm3_4_shares {ι : Type*} (s : Finset ι) (H : ι → ℝ) (cB : ℝ) (hcB : 0 < cB)
    (hH : ∀ j ∈ s, 0 ≤ H j) :
    ∑ j ∈ s, leakageShare cB s H j ≤ 2 * cB ∧
      ∑ j ∈ s, H j / leakageShare cB s H j ≤ (∑ j ∈ s, Real.sqrt (H j)) ^ 2 / cB :=
  thm3_4_shares_proof s H cB hcB hH

/-- **Proof of Theorem 3(4), `PSL₂(q)`**: `|A₇| = 2520`, and no `PSL₂(q')` has
order `2520`: `q'³ - q' ≠ 2520` (even `q'`, straddled by `8` and `16`) and
`(q'³ - q')/2 ≠ 2520` (odd `q'`, straddled by `17` and `19`), for every natural `q'`. -/
theorem thm3_4_dickson_2520 :
    Fintype.card (alternatingGroup (Fin 7)) = 2520 ∧
      (∀ q : ℕ, q ^ 3 - q ≠ 2520 ∧ q ^ 3 - q ≠ 2 * 2520) ∧
      8 ^ 3 - 8 < 2520 ∧ 2520 < 16 ^ 3 - 16 ∧
      (17 ^ 3 - 17) / 2 < 2520 ∧ 2520 < (19 ^ 3 - 19) / 2 :=
  thm3_4_dickson_2520_proof

/-- **Proof of Theorem 3(4), `S_m, A_m`**: for `n ≥ binom(m, 2)`, `√m ≤ √2 n^{1/4}`; for
`n ≥ (m/9)⁹` (which holds when `n ≥ binom(m, 9)`, by `thm3_2_choose`), `m^{3/2} ≤ 27 n^{1/6}` and
`m log(2m) ≤ 54 n^{1/6}`; so `S ≪ m^{3/2}` and `m log(2m)` are `O(n^{1/6})`. -/
theorem thm3_4_symmetric (m n : ℝ) (hm : 2 ≤ m) :
    (m * (m - 1) / 2 ≤ n → Real.sqrt m ≤ Real.sqrt 2 * n ^ (1 / 4 : ℝ)) ∧
      ((m / 9) ^ 9 ≤ n → m ^ (3 / 2 : ℝ) ≤ 27 * n ^ (1 / 6 : ℝ) ∧
        m * Real.log (2 * m) ≤ 54 * n ^ (1 / 6 : ℝ)) :=
  thm3_4_symmetric_proof m n hm

/-- **Proof of Theorem 3(4), tower composition**: with steps of degrees
`n_i ≥ 2`, `a_i ≪ n_i^{α/2}`, `1 ≤ b_i ≪ n_i^α`, `a_i² b_i ≪ n_i^α` and `B = max b_i = b_j`,
we get `A² B ≪ d^α` for `A = Σ a_i` and `d = Π n_i`, with a constant independent of the
tower. -/
theorem thm3_4_tower (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C) : ∃ K : ℝ,
    ∀ (s : Finset ℕ) (n a b : ℕ → ℝ) (j : ℕ), j ∈ s →
      (∀ i ∈ s, 2 ≤ n i) → (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ C * n i ^ (α / 2)) →
      (∀ i ∈ s, 1 ≤ b i ∧ b i ≤ C * n i ^ α) → (∀ i ∈ s, a i ^ 2 * b i ≤ C * n i ^ α) →
      (∀ i ∈ s, b i ≤ b j) →
      (∑ i ∈ s, a i) ^ 2 * b j ≤ K * (∏ i ∈ s, n i) ^ α :=
  thm3_4_tower_proof α C hα hC

/-- **Proof of Theorem 3(2), (2)**: `binom(m, k) ≥ (m/k)^k ≥ 2^k` for
`1 ≤ k ≤ m/2`. -/
theorem thm3_2_choose (m k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    ((m : ℝ) / k) ^ k ≤ (m.choose k : ℝ) ∧ 2 ^ k ≤ m.choose k :=
  thm3_2_choose_proof m k hk hkm

/-- **Proof of Theorem 3(2), (B.1)**: with `n = binom(m, k)^b`,
`1 ≤ k ≤ m/2`, `m ≤ r` and `v = log(2r)`,
`(b - 1) log(r + 1) + b k log m ≪ v log n` (explicitly, `≤ 3 v log n`). -/
theorem thm3_2_ord_sub_deg (b k m r : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (hmr : m ≤ r) :
    ((b : ℝ) - 1) * Real.log ((r : ℝ) + 1) + b * k * Real.log m ≤
      3 * Real.log (2 * (r : ℝ)) * Real.log (((m.choose k : ℕ) : ℝ) ^ b) :=
  thm3_2_ord_sub_deg_proof b k m r hb hk hkm hmr

/-- **Proof of Theorem 3(2), the moments**: with the hypergeometric factorial
moments `E[X] = zk/m` and `E[X(X-1)] = z(z-1)k(k-1)/(m(m-1))` (the hypotheses),
`E[X²]/E[X] = 1 + (z-1)(k-1)/(m-1)`. -/
theorem thm3_2_moments (z k m EX EX2 : ℝ) (hz : 0 < z) (hk : 0 < k) (hm : 1 < m)
    (h1 : EX = z * k / m) (h2 : EX2 = z * (z - 1) * k * (k - 1) / (m * (m - 1)) + z * k / m) :
    EX2 / EX = 1 + (z - 1) * (k - 1) / (m - 1) :=
  thm3_2_moments_proof z k m EX EX2 hz hk hm h1 h2

/-- **Proof of Theorem 3(2), (2)**: `(m - k)/(m - 1) ≥ 1/2` for `1 ≤ k ≤ m/2`. -/
theorem thm3_2_half (m k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    (1 : ℝ) / 2 ≤ ((m : ℝ) - k) / ((m : ℝ) - 1) :=
  thm3_2_half_proof m k hk hkm

/-- **Proof of Theorem 3(2), (2), concavity**: for `a_i ∈ [0, 1]`,
`1 - Π(1 - a_i/2) ≥ (1/2)(1 - Π(1 - a_i))`. -/
theorem thm3_2_concave {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    (1 - ∏ i ∈ s, (1 - a i)) / 2 ≤ 1 - ∏ i ∈ s, (1 - a i / 2) :=
  thm3_2_concave_proof s a ha

/-- **Proof of Theorem 3(2), (3) Assembly**: with `δ_{L_0} = δ_ℚ = 0`,
`δ_{L_s} = δ_F`, `Δ_i = δ_{L_{i+1}} - δ_{L_i}` and `δ_M ≤ δ_F + 2 Σ Δ_i`, we get
`δ_M ≤ 3 δ_F`. -/
theorem thm3_2_assembly (s : ℕ) (δ Δ : ℕ → ℝ) (δM δF : ℝ) (h0 : δ 0 = 0) (hF : δ s = δF)
    (hΔ : ∀ i, Δ i = δ (i + 1) - δ i) (hM : δM ≤ δF + 2 * ∑ i ∈ Finset.range s, Δ i) :
    δM ≤ 3 * δF :=
  thm3_2_assembly_proof s δ Δ δM δF h0 hF hΔ hM

/-- **Theorem 4(1), Taylor-block minimum**: with `ℓ ≥ 2`, `0 ≤ ρ < 1`,
`L_T/T ≥ (2/3)(ℓ - 1) k₀` and a nonpositive witness minimum
`-(ℓ + ρ) h₀ + (L_T/T) h(1:z) ≤ 0`, we get `h(1:z) ≤ (9/2) h₀ / k₀`. Here `LT` stands for
`L_T/T` and `h` for `h(1:z)`. -/
theorem thm4_1_taylor (ℓ ρ k₀ h h₀ LT : ℝ) (hℓ : 2 ≤ ℓ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hk : 0 < k₀) (hh : 0 ≤ h) (hLT : 2 / 3 * (ℓ - 1) * k₀ ≤ LT)
    (hmin : -(ℓ + ρ) * h₀ + LT * h ≤ 0) :
    h ≤ 9 / 2 * h₀ / k₀ :=
  thm4_1_taylor_proof ℓ ρ k₀ h h₀ LT hℓ hρ0 hρ hk hh hLT hmin

/-- **Theorem 4(1), quadratic subfield**: from
`δ_F ≤ (D - 1)(log(2C) + 2 h(1:z))` and `h(1:z) ≤ (9/2) h₀/k₀`,
`h₀ ≥ (k₀/9)(δ_F/(D - 1) - log(2C))`. -/
theorem thm4_1_quadratic (D δF C h h₀ k₀ : ℝ) (hD : 2 ≤ D) (hk : 0 < k₀)
    (hδ : δF ≤ (D - 1) * (Real.log (2 * C) + 2 * h)) (hh : h ≤ 9 / 2 * h₀ / k₀) :
    k₀ / 9 * (δF / (D - 1) - Real.log (2 * C)) ≤ h₀ :=
  thm4_1_quadratic_proof D δF C h h₀ k₀ hD hk hδ hh

/-- **Theorem 4(2), from the support count to the log house**: from
`J 2^w exp(2 Y₁') ≥ √f / (16 · 2^w)` we get
`Y₁' ≥ (log f)/4 - w log 2 - (log 16 + log J)/2`. -/
theorem thm4_2_log_house (J w f Y₁' : ℝ) (hJ : 0 < J) (hf : 0 < f)
    (h : Real.sqrt f / (16 * 2 ^ w) ≤ J * 2 ^ w * Real.exp (2 * Y₁')) :
    Real.log f / 4 - w * Real.log 2 - (Real.log 16 + Real.log J) / 2 ≤ Y₁' :=
  thm4_2_log_house_proof J w f Y₁' hJ hf h

/-- **Theorem 4(2), the `exp(390X)` wall**: from `Y₁ ≤ exp(-390X) H` and
`b c Y₁ ≥ Q`, `H ≥ exp(390X) Q / (bc)`. -/
theorem thm4_2_exp390 (H X Y₁ Q b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hY : Y₁ ≤ Real.exp (-(390 * X)) * H) (hQ : Q ≤ b * c * Y₁) :
    Real.exp (390 * X) / (b * c) * Q ≤ H :=
  thm4_2_exp390_proof H X Y₁ Q b c hb hc hY hQ

/-- **Theorem 4(3), the quadratic family**: `(P² + 2)² - 4 = P²(P² + 4)`, and a
root `x` of `x² - (P² + 2)x + 1 = 0` satisfies `(x - 1)² = P² x`. -/
theorem thm4_3_family {R : Type*} [CommRing R] (P x : R)
    (hx : x ^ 2 - (P ^ 2 + 2) * x + 1 = 0) :
    (P ^ 2 + 2) ^ 2 - 4 = P ^ 2 * (P ^ 2 + 4) ∧ (x - 1) ^ 2 = P ^ 2 * x :=
  thm4_3_family_proof P x hx

/-- **Theorem 4(3), the lower bound**: along a sequence with `h → ∞`,
`h_{K_Y} ≥ (1 - 4/m₀) h - K`, `h_A ≤ C h + K`, `0 ≤ δ_F ≤ h + K` and the uniform estimate
`h_{K_Y} ≤ ξ h_A + B δ_F + K`, we get `B ≥ 1 - 4/m₀ - C ξ` whenever the latter is positive.
The four estimates along the family are the hypotheses. -/
theorem thm4_3_lower (m₀ ξ B C K : ℝ) (hm : 4 < m₀) (hξ : 0 ≤ ξ) (hC : 0 ≤ C)
    (hpos : 0 < 1 - 4 / m₀ - C * ξ)
    (hseq : ∀ L : ℝ, ∃ hK hA δ h : ℝ, L ≤ h ∧ (1 - 4 / m₀) * h - K ≤ hK ∧ hA ≤ C * h + K ∧
      0 ≤ δ ∧ δ ≤ h + K ∧ hK ≤ ξ * hA + B * δ + K) :
    1 - 4 / m₀ - C * ξ ≤ B :=
  thm4_3_lower_proof m₀ ξ B C K hm hξ hC hpos hseq

/-! ## III. Relative Szpiro and Diophantine applications (Theorems 5-6, Section 4, Appendix D) -/

/-- **Lemma 4.1 , arithmetic form**: at a finite place
`v ∤ 6` (so `ord_v 1728 = 0` and `L_v = c`), with `a = ord c₄`, `b = ord c₆`, `c = ord Δ_min`,
conductor exponent `f`, `t = min(3a, 2b, c)` and `r = 1` iff `3a, 2b, c` are not all equal:
`r + t ≤ a + b + f`. The local inputs are hypotheses: additive reduction (`a > 0` and `c > 0`)
has `f = 2` [Sil09]; bad reduction has `f ≥ 1`; minimality excludes `a ≥ 4` and `b ≥ 6`. -/
theorem lem4_1_local (a b c f : ℕ) (hadd : 0 < a → 0 < c → f = 2) (hbad : 0 < c → 1 ≤ f)
    (hmin : ¬ (4 ≤ a ∧ 6 ≤ b)) :
    (if 3 * a = 2 * b ∧ 2 * b = c then 0 else 1) + min (3 * a) (min (2 * b) c) ≤
      a + b + f :=
  lem4_1_local_proof a b c f hadd hbad hmin

/-- **Lemma 4.1, the printed check**: for every integer `1 ≤ t < 12`,
`⌈t/3⌉ + ⌈t/2⌉ ≥ t - 1`. -/
theorem lem4_1_check : ∀ t : ℕ, 1 ≤ t → t < 12 → t - 1 ≤ (t + 2) / 3 + (t + 1) / 2 :=
  lem4_1_check_proof

/-- **Lemma 4.1  for an actual minimal Weierstrass equation, at every finite
place**: over the fraction field `K` (characteristic zero) of a discrete
valuation ring `R`, let `W` be an elliptic Weierstrass curve that is minimal over `R`, with
`j ∉ {0, 1728}`; write `ord` for the order of the valuation, `x = j/1728`, and `r = 0` exactly when
`x` and `x - 1` are units (no contact with `{0, 1, ∞}`). Then
`r + min(3 ord c₄, 2 ord c₆, ord Δ + ord 1728) ≤ ord c₄ + ord c₆ + f + 4 ord 6`.
At `v ∤ 6` (`ord 6 = 0`) this is (4.1); above `2` and `3` the error `4 ord 6` is the
paper's `t_v ≪ 1 + ord_v 6`. The conductor inputs are the hypotheses: away from `6`, bad
reduction has `f ≥ 1` and additive reduction has `f ≥ 2` [Sil09]. -/
theorem lem4_1_local_weierstrass {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsMinimal R] [W.IsElliptic] (hj : W.j ≠ 0) (hj' : W.j ≠ 1728)
    (f : ℕ)
    (hbad : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) 6 = 1 → ¬ W.HasGoodReduction R → 1 ≤ f)
    (hadd : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) 6 = 1 → W.HasAdditiveReduction R → 2 ≤ f) :
    (if IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (W.j / 1728) = 1 ∧
        IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
          (W.j / 1728 - 1) = 1 then 0 else 1) +
      min (3 * (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) W.c₄)).toNat)
        (min (2 * (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
            (IsDiscreteValuationRing.maximalIdeal R) W.c₆)).toNat)
          ((-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
              (IsDiscreteValuationRing.maximalIdeal R) W.Δ)).toNat +
            (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
              (IsDiscreteValuationRing.maximalIdeal R) 1728)).toNat)) ≤
      (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) W.c₄)).toNat +
        (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) W.c₆)).toNat + f +
        4 * (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal R) 6)).toNat :=
  lem4_1_local_weierstrass_proof W hj hj' f hbad hadd

/-- **Proof of Theorem 5(1), `j ∈ {0, 1728}`**: for a minimal elliptic Weierstrass
curve over the fraction field of a discrete valuation ring with `j = 0` or `j = 1728`,
`ord Δ ≤ 6 f + 23 ord 6` (the paper: `c ≪ 1 + ord_v 6` above `6`, and `c < 12` with `f = 2` at
bad places `v ∤ 6`). The conductor input (additive reduction away from `6` has `f ≥ 2`) is the
hypothesis. -/
theorem thm5_exceptional_j {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsMinimal R] [W.IsElliptic] (hj : W.j = 0 ∨ W.j = 1728)
    (f : ℕ)
    (hadd : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) 6 = 1 → W.HasAdditiveReduction R → 2 ≤ f) :
    (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) W.Δ)).toNat ≤
      6 * f + 23 * (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) 6)).toNat :=
  thm5_exceptional_j_proof W hj f hadd

/-- **Proof of Theorem 5(1)-(2), local-to-global transfer**: for finitely many
places, each given by a discrete valuation ring `R i` with fraction field `K` (characteristic
zero), minimal elliptic models `W i` with `j ∉ {0, 1728}` and weights `ω_i ≥ 0`, summing
Lemma 4.1 and absorbing `(5/6) H*` at the tolerance `η = ε/(36 + 5ε)` gives
`h(x) + T ≤ (6 + ε)(C + penalty + 4 Σ ω_i ord_i 6 + err/2) + (6 + 5ε/6) cost`, where
`T = Σ ω_i t_i`, `C = Σ ω_i f_i`, and `penalty` is `Δ`, `Δ/2` or `min(1, m/(2n)) Δ`.
The inputs are the hypotheses: the conductor inputs away from `6`, the product-formula bounds
`3 Σ ω_i ord c₄ ≤ h(x) + T` and `2 Σ ω_i ord c₆ ≤ h(x) + T + err`, and the three-marked line
bound [Goe26a, Theorem 4] `h(x) ≤ (1 + η)(R + penalty) + cost` (heights enter as real numbers). -/
theorem thm5_transfer {ι K : Type*} [Field K] [CharZero K]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    [∀ i, IsDiscreteValuationRing (R i)] [∀ i, Algebra (R i) K] [∀ i, IsFractionRing (R i) K]
    (W : ι → WeierstrassCurve K) [∀ i, (W i).IsMinimal (R i)] [∀ i, (W i).IsElliptic]
    (S : Finset ι) (weight : ι → ℝ) (f : ι → ℕ)
    (xHeight penalty err cost ε : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hε : 0 ≤ ε)
    (hj : ∀ i ∈ S, (W i).j ≠ 0 ∧ (W i).j ≠ 1728) :
    let val := fun i => IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal (R i))
    let ord := fun i (x : K) => (-WithZero.log (val i x)).toNat
    let common := ∑ i ∈ S, weight i *
      (min (3 * ord i (W i).c₄)
        (min (2 * ord i (W i).c₆) (ord i (W i).Δ + ord i 1728)) : ℕ)
    let marks := ∑ i ∈ S, weight i *
      (if val i ((W i).j / 1728) = 1 ∧ val i ((W i).j / 1728 - 1) = 1 then 0 else 1 : ℕ)
    (∀ i ∈ S, val i 6 = 1 → ¬(W i).HasGoodReduction (R i) → 1 ≤ f i) →
    (∀ i ∈ S, val i 6 = 1 → (W i).HasAdditiveReduction (R i) → 2 ≤ f i) →
    3 * (∑ i ∈ S, weight i * ord i (W i).c₄) ≤ xHeight + common →
    2 * (∑ i ∈ S, weight i * ord i (W i).c₆) ≤ xHeight + common + err →
    xHeight ≤ (1 + ε / (36 + 5 * ε)) * (marks + penalty) + cost →
    xHeight + common ≤ (6 + ε) * ((∑ i ∈ S, weight i * f i) + penalty +
      4 * (∑ i ∈ S, weight i * ord i 6) + err / 2) + (6 + 5 * ε / 6) * cost :=
  thm5_transfer_proof R W S weight f xHeight penalty err cost ε hw hε hj

/-- **Proof of Theorem 5(1)-(2), summing (4.1)**: with weights
`ω_v ≥ 0`, `Σ ω_v A_v ≤ H*` (`A_v = 3a_v`), `Σ ω_v B_v ≤ H* + log 2` (`B_v = 2b_v`) and
`Σ ω_v f_v = C`: `Σ ω_v (r_v + t_v) ≤ (5/6) H* + C + (log 2)/2`. -/
theorem thm5_sum {ι : Type*} (s : Finset ι) (ω r t a b f : ι → ℝ) (Hs C : ℝ)
    (hω : ∀ v ∈ s, 0 ≤ ω v) (hloc : ∀ v ∈ s, r v + t v ≤ a v + b v + f v)
    (hA : ∑ v ∈ s, ω v * (3 * a v) ≤ Hs) (hB : ∑ v ∈ s, ω v * (2 * b v) ≤ Hs + Real.log 2)
    (hC : ∑ v ∈ s, ω v * f v = C) :
    ∑ v ∈ s, ω v * (r v + t v) ≤ 5 / 6 * Hs + C + Real.log 2 / 2 :=
  thm5_sum_proof s ω r t a b f Hs C hω hloc hA hB hC

/-- **Proof of Theorem 5(1)-(2), the choice of `η`**: for `ε > 0` and
`0 < η ≤ ε/(36 + 5ε)`, `6(1 + η)/(1 - 5η) ≤ 6 + ε`. -/
theorem thm5_eta (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε / (36 + 5 * ε)) :
    6 * (1 + η) / (1 - 5 * η) ≤ 6 + ε :=
  thm5_eta_proof ε η hε hη hηε

/-- **Proof of Theorem 5(1)-(2), absorbing `(5/6) H*`**: from
`H* ≤ (1 + η)((5/6) H* + C + b₀ Δ) + K` ([Goe26a, Theorem 4] with the summed local bound, the
hypothesis), `C, Δ, b₀ ≥ 0` and `0 < η ≤ ε/(36 + 5ε)`:
`H* ≤ (6 + ε)(C + b₀ Δ) + 6K/(1 - 5η)`. -/
theorem thm5_absorb (ε η Hs C Δ b₀ K : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / (36 + 5 * ε)) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ) (hb₀ : 0 ≤ b₀)
    (h : Hs ≤ (1 + η) * (5 / 6 * Hs + C + b₀ * Δ) + K) :
    Hs ≤ (6 + ε) * (C + b₀ * Δ) + 6 / (1 - 5 * η) * K :=
  thm5_absorb_proof ε η Hs C Δ b₀ K hε hη hηε hC hΔ hb₀ h

/-- **Theorem 5(2), the generic slope (1.8)**: with
`b₀ = 1/2`, `(6 + ε)(C + Δ/2) ≤ (6 + ε) C + (3 + ε) Δ` for `Δ ≥ 0`; on an `n`-dimensional locus
`b₀ = min(1, m/(2n)) ≤ 1`. -/
theorem thm5_generic (ε C Δ m n : ℝ) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    (6 + ε) * (C + 1 / 2 * Δ) ≤ (6 + ε) * C + (3 + ε) * Δ ∧ min 1 (m / (2 * n)) ≤ 1 :=
  thm5_generic_proof ε C Δ m n hε hΔ

/-- **Theorem 5(3), the three endpoint walls**: along a family, let `Q n` be any of `D(E)`, `H(E)`,
`h(j(E))`, `12 h_Falt(E/F)`, `12 h_st(E)`, each at least `h(j(E)) - K₀` (the hypothesis), with
conductor heights `C n ≥ 0` and relative discriminants `Δ n ≥ 0`.
(1) If `C` stays bounded and `h(j) - 6Δ → ∞`, no bound `Q ≤ A C + B Δ + K` with `B ≤ 6` holds
along the family. (2) If `C` stays bounded and `h(j) - 3Δ → ∞`, none holds with `B ≤ 3`.
(3) If `Δ` stays bounded and `h(j) - 6C → ∞`, none holds with `A ≤ 6`, whatever `B`.
The family properties are the hypotheses; Appendix D.1 constructs the families. -/
theorem thm5_3_walls (hj Q C Δ : ℕ → ℝ) (K₀ A B K : ℝ) (hQ : ∀ n, hj n ≤ Q n + K₀)
    (hC0 : ∀ n, 0 ≤ C n) (hΔ0 : ∀ n, 0 ≤ Δ n) :
    ((∃ M : ℝ, ∀ n, C n ≤ M) →
        Filter.Tendsto (fun n => hj n - 6 * Δ n) Filter.atTop Filter.atTop →
        B ≤ 6 → ¬ ∀ n, Q n ≤ A * C n + B * Δ n + K) ∧
      ((∃ M : ℝ, ∀ n, C n ≤ M) →
        Filter.Tendsto (fun n => hj n - 3 * Δ n) Filter.atTop Filter.atTop →
        B ≤ 3 → ¬ ∀ n, Q n ≤ A * C n + B * Δ n + K) ∧
      ((∃ M : ℝ, ∀ n, Δ n ≤ M) →
        Filter.Tendsto (fun n => hj n - 6 * C n) Filter.atTop Filter.atTop →
        A ≤ 6 → ¬ ∀ n, Q n ≤ A * C n + B * Δ n + K) :=
  thm5_3_walls_proof hj Q C Δ K₀ A B K hQ hC0 hΔ0

/-- **Proof of Theorem 6(1), Hall's local check**:
`⌈T/3⌉ + ⌈T/2⌉ + ⌈T/6⌉ ≥ T`, with strict inequality unless `6 ∣ T`. -/
theorem thm6_1_hall_ceil (T : ℕ) :
    T ≤ (T + 2) / 3 + (T + 1) / 2 + (T + 5) / 6 ∧
      (¬ 6 ∣ T → T + 1 ≤ (T + 2) / 3 + (T + 1) / 2 + (T + 5) / 6) :=
  thm6_1_hall_ceil_proof T

/-- **Proof of Theorem 6(1), Hall's local bound**: with `a, b, C` the orders of
`x, y, c`, `T = min(3a, 2b, C)` and `r = 1` iff `3a, 2b, C` are not all equal (contact with
`{0, 1, ∞}`): `r + T ≤ a + b + ⌈C/6⌉`. No hypotheses. -/
theorem thm6_1_hall_local (a b C : ℕ) :
    (if 3 * a = 2 * b ∧ 2 * b = C then 0 else 1) + min (3 * a) (min (2 * b) C) ≤
      a + b + (C + 5) / 6 :=
  thm6_1_hall_local_proof a b C

/-- **Proof of Theorem 6(1), Hall**: `6⌈C/6⌉ - C ≤ 5 · 1_{6 ∤ C}`. -/
theorem thm6_1_hall_six (C : ℕ) : 6 * ((C + 5) / 6) - C ≤ if 6 ∣ C then 0 else 5 :=
  thm6_1_hall_six_proof C

/-- **Proof of Theorem 6(1), assembling Hall's bound**: from
`max(3h(x), 2h(y)) ≤ H + h(c) - U + log 2`, `H ≤ (6 + ε)(s + Δ + X) + K`
(`X = Σ ω_v ⌈C/6⌉`), `6X - U ≤ 5 R₆(c)` and `X ≤ h(c)`:
`max(3h(x), 2h(y)) ≤ (1 + ε) h(c) + 5 R₆(c) + (6 + ε)(s + Δ) + K + log 2`. -/
theorem thm6_1_hall_assembly (Mx H hc U X s Δ R6 ε K : ℝ) (hε : 0 ≤ ε)
    (hM : Mx ≤ H + hc - U + Real.log 2) (hH : H ≤ (6 + ε) * (s + Δ + X) + K)
    (hX6 : 6 * X - U ≤ 5 * R6) (hXc : X ≤ hc) :
    Mx ≤ (1 + ε) * hc + 5 * R6 + (6 + ε) * (s + Δ) + K + Real.log 2 :=
  thm6_1_hall_assembly_proof Mx H hc U X s Δ R6 ε K hε hM hH hX6 hXc

/-- **Proof of Theorem 6(2), the uniform gap**: for positive integers with
`σ = 1/p + 1/q + 1/r < 1`, `1 - σ ≥ 1/42`, reached at `(2, 3, 7)`. -/
theorem thm6_2_gap (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hσ : (1 : ℚ) / p + 1 / q + 1 / r < 1) :
    (1 : ℚ) / 42 ≤ 1 - (1 / p + 1 / q + 1 / r) ∧ (1 : ℚ) - (1 / 2 + 1 / 3 + 1 / 7) = 1 / 42 :=
  thm6_2_gap_proof p q r hp hq hr hσ

/-- **Proof of Theorem 6(2), absorbing `σH`**: from
`H ≤ (1 + η)(σ H + s + Δ) + K` ([Goe26a, Theorem 4] with `R ≤ σH + s`, the hypothesis),
`0 ≤ σ ≤ 41/42`, `H ≥ 0`, `s + Δ ≥ 0` and `0 < η ≤ ε/(42 + 41ε)`:
`(1 - σ) H ≤ (1 + ε)(s + Δ) + max(K, 0)/(1 - 41η)`. -/
theorem thm6_2_absorb (ε η σ H s Δ K : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / (42 + 41 * ε)) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 41 / 42) (hH : 0 ≤ H)
    (hsΔ : 0 ≤ s + Δ) (h : H ≤ (1 + η) * (σ * H + s + Δ) + K) :
    (1 - σ) * H ≤ (1 + ε) * (s + Δ) + max K 0 / (1 - 41 * η) :=
  thm6_2_absorb_proof ε η σ H s Δ K hε hη hηε hσ0 hσ hH hsΔ h

/-- **Proof of Theorem 6(2), removing `Δ` for equal exponents**: with
`n h(P) ≤ K(Z + h_c + Δ_L)` (the bound over `L = k(P, [A:B:C])`),
`Δ_L = δ_L - δ_k ≤ K(1 + h(P) + h_c)` (Lemma 4.2 for the primitive element),
`h(P) ≥ 1/(K B(k))` ([AZ00], [Vou96]), `Z(k) ≥ 1`, `h_c ≥ 0`, `B(k) ≥ 1` and `K ≥ 1` (all
hypotheses), the exponent obeys `n ≤ 3K³ B(k)(Z(k) + h_c)`, free of `Δ`. -/
theorem thm6_2_delta_free (n h K Z hc B ΔL : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hc0 : 0 ≤ hc)
    (hB : 1 ≤ B) (hh : 0 < h) (hn : n * h ≤ K * (Z + hc + ΔL))
    (hΔ : ΔL ≤ K * (1 + h + hc)) (hlow : 1 ≤ K * B * h) :
    n ≤ 3 * K ^ 3 * B * (Z + hc) :=
  thm6_2_delta_free_proof n h K Z hc B ΔL hK hZ hc0 hB hh hn hΔ hlow

/-- **Proof of Theorem 6(4), modular curves**: from the genus formula
`g = 1 + d/12 - e₂/4 - e₃/3 - s/2` [DS05] (the hypothesis),
`(2g - 2 + s)/d = 1/6 - e₂/(2d) - 2e₃/(3d)`. -/
theorem thm6_4_modular (g d s e₂ e₃ : ℝ) (hd : d ≠ 0)
    (hgenus : g = 1 + d / 12 - e₂ / 4 - e₃ / 3 - s / 2) :
    (2 * g - 2 + s) / d = 1 / 6 - e₂ / (2 * d) - 2 * e₃ / (3 * d) :=
  thm6_4_modular_proof g d s e₂ e₃ hd hgenus

/-- **Proof of Theorem 6(4), Belyi maps**: Riemann-Hurwitz
`2g - 2 = -2d + Σ (e_P - 1)` with total ramification `3d - s` over `{0, 1, ∞}` (the hypotheses)
gives `2g - 2 + s = d`. -/
theorem thm6_4_belyi (g d s ram : ℝ) (hRH : 2 * g - 2 = -2 * d + ram) (hram : ram = 3 * d - s) :
    2 * g - 2 + s = d :=
  thm6_4_belyi_proof g d s ram hRH hram

/-- **Proof of Theorem 6(4), torsion-free modular curves**: from
`(1/6 - η) h ≤ X + K` with `X ≥ 0` and `0 < η ≤ ε/(36 + 6ε)`:
`h ≤ (6 + ε) X + 6K/(1 - 6η)`. -/
theorem thm6_4_six (ε η h X K : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε / (36 + 6 * ε))
    (hX : 0 ≤ X) (h1 : (1 / 6 - η) * h ≤ X + K) :
    h ≤ (6 + ε) * X + 6 / (1 - 6 * η) * K :=
  thm6_4_six_proof ε η h X K hε hη hηε hX h1

/-- **Proof of Theorem 6(4), Legendre form**: with `u = (x - e₁)/(e₂ - e₁)` and
`λ = (e₃ - e₁)/(e₂ - e₁)`, `(x - e₁)(x - e₂)(x - e₃) = (e₂ - e₁)³ u(u - 1)(u - λ)`. -/
theorem thm6_4_legendre_form {K : Type*} [Field K] (x e₁ e₂ e₃ : K) (h : e₂ - e₁ ≠ 0) :
    (x - e₁) * (x - e₂) * (x - e₃) = (e₂ - e₁) ^ 3 * ((x - e₁) / (e₂ - e₁) *
      ((x - e₁) / (e₂ - e₁) - 1) * ((x - e₁) / (e₂ - e₁) - (e₃ - e₁) / (e₂ - e₁))) :=
  thm6_4_legendre_form_proof x e₁ e₂ e₃ h

/-- **Proof of Theorem 6(4), doubling in the `u`-coordinate**: on the Legendre curve
`v² = u(u - 1)(u - λ)` over a field of characteristic `≠ 2`, the `X`-coordinate of `2(u, v)`
(Mathlib's tangent-line `addX` with `slope`) is `(u² - λ)² / (4u(u - 1)(u - λ))`, for `v ≠ 0`. -/
theorem thm6_4_doubling {K : Type*} [Field K] [DecidableEq K] (lam u v : K)
    (h2 : (2 : K) ≠ 0) (hP : v ^ 2 = u * (u - 1) * (u - lam)) (hv : v ≠ 0) :
    (legendreCurve lam).toAffine.addX u u ((legendreCurve lam).toAffine.slope u u v v) =
      (u ^ 2 - lam) ^ 2 / (4 * u * (u - 1) * (u - lam)) :=
  thm6_4_doubling_proof lam u v h2 hP hv

/-- **Proof of Theorem 6(4), iterating the doubling bound**: from
`a_{j+1} ≤ 4 a_j + K` with `K ≥ 0`, `4^{-j} a_j ≤ a_0 + K/3` for every `j`. -/
theorem thm6_4_iterate (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ j, a (j + 1) ≤ 4 * a j + K)
    (j : ℕ) :
    a j / 4 ^ j ≤ a 0 + K / 3 :=
  thm6_4_iterate_proof a K hK h j

/-- **Appendix D.1, the Legendre family**: `y² = X(X - 1)(X - λ)` has discriminant
`16 λ² (1 - λ)²`, `c₄ = 16(1 - λ + λ²)`, and `j = c₄³/Δ = 256(1 - λ + λ²)³/(λ²(1 - λ)²)`. -/
theorem appD_legendre {K : Type*} [Field K] (lam : K) :
    (legendreCurve lam).Δ = 16 * lam ^ 2 * (1 - lam) ^ 2 ∧
      (legendreCurve lam).c₄ = 16 * (1 - lam + lam ^ 2) ∧
      (legendreCurve lam).c₄ ^ 3 / (legendreCurve lam).Δ =
        256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) :=
  appD_legendre_proof lam

/-- **Appendix D.1, the `2`-isogenous curve**:
`y² = X³ + 2(1 + λ)X² + (1 - λ)²X` has discriminant `256 λ (1 - λ)⁴`, `c₄ = 16(1 + 14λ + λ²)`
and `j' = 16(1 + 14λ + λ²)³/(λ(1 - λ)⁴)`. -/
theorem appD_isogenous {K : Type*} [Field K] (lam : K) :
    (isogenousCurve lam).Δ = 256 * lam * (1 - lam) ^ 4 ∧
      (isogenousCurve lam).c₄ = 16 * (1 + 14 * lam + lam ^ 2) ∧
      (isogenousCurve lam).c₄ ^ 3 / (isogenousCurve lam).Δ =
        16 * (1 + 14 * lam + lam ^ 2) ^ 3 / (lam * (1 - lam) ^ 4) :=
  appD_isogenous_proof lam

/-- **Appendix D.1, principal units**: for an odd prime `l` and
`U ≡ 1 + l (mod l²)`, `ord_l(U^{l^{r₀}} - 1) = r₀ + 1` for every `r₀ ≥ 0`. -/
theorem appD_principal_unit (l U r₀ : ℕ) (hl : l.Prime) (hodd : Odd l)
    (hU : U % l ^ 2 = (1 + l) % l ^ 2) :
    padicValNat l (U ^ (l ^ r₀) - 1) = r₀ + 1 :=
  appD_principal_unit_proof l U r₀ hl hodd hU

/-- **Appendix D.1, global endpoint**: in characteristic zero, with
`T₀ = m^m/(m - 1)^{m-1}` (`m ≥ 2`), `X^m - T₀(X - 1)` has a root of multiplicity exactly two at
`m/(m - 1)` (the polynomial and its first derivative vanish there, the second derivative does not),
and it is the only common zero of the polynomial and its derivative. (The reduction at a large
prime used in the paper is not part of the statement.) -/
theorem appD_double_root {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 2 ≤ m) :
    ((m : K) / ((m : K) - 1)) ^ m - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) *
        ((m : K) / ((m : K) - 1) - 1) = 0 ∧
      (m : K) * ((m : K) / ((m : K) - 1)) ^ (m - 1) - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) = 0 ∧
      (m : K) * ((m : K) - 1) * ((m : K) / ((m : K) - 1)) ^ (m - 2) ≠ 0 ∧
      ∀ X : K, X ^ m - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) * (X - 1) = 0 →
        (m : K) * X ^ (m - 1) - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) = 0 →
        X = (m : K) / ((m : K) - 1) :=
  appD_double_root_proof m hm

/-- **Appendix D.1, `m = 2`**: `X ↦ X/(X - 1)` fixes `X²/(X - 1)`. -/
theorem appD_m2_symmetry {K : Type*} [Field K] (X : K) (hX : X - 1 ≠ 0) :
    (X / (X - 1)) ^ 2 / (X / (X - 1) - 1) = X ^ 2 / (X - 1) :=
  appD_m2_symmetry_proof X hX

/-- **Appendix D.2, the unit counterexample**: over `ℚ(√5)` with `φ = (1 + √5)/2`, for
pairwise coprime `p, q, r ≥ 4` there is `t > 0` with `t ≡ -1 (mod p)`, `t ≡ 0 (mod q)`,
`t ≡ -2 (mod r)` such that `x = φ^{(t+1)/p}`, `y = φ^{t/q}`, `z = φ^{(t+2)/r}` satisfy
`x^p + y^q = z^r` with pairwise distinct exponents (non-torsion ratios, as `φ > 1`). -/
theorem appD_unit (p q r : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ∃ t e₁ e₂ e₃ : ℕ, 0 < t ∧ p * e₁ = t + 1 ∧ q * e₂ = t ∧ r * e₃ = t + 2 ∧
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      (Real.goldenRatio ^ e₁) ^ p + (Real.goldenRatio ^ e₂) ^ q = (Real.goldenRatio ^ e₃) ^ r :=
  appD_unit_proof p q r hp hq hr hpq hpr hqr

/-- **Appendix D.2, the unit counterexample in `ℤ[φ]`**: for pairwise coprime
`p, q, r ≥ 4` there are units `x, y, z` of the ring `ℤ[φ]` generated by the golden ratio with
`x^p + y^q = z^r` and non-torsion ratios (`x^n ≠ y^n`, `y^n ≠ z^n`, `x^n ≠ z^n` for all `n > 0`). -/
theorem appD_unit_ring (p q r : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ∃ x y z : Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ), IsUnit x ∧ IsUnit y ∧ IsUnit z ∧
      x ^ p + y ^ q = z ^ r ∧ ∀ n : ℕ, 0 < n → x ^ n ≠ y ^ n ∧ y ^ n ≠ z ^ n ∧ x ^ n ≠ z ^ n :=
  appD_unit_ring_proof p q r hp hq hr hpq hpr hqr

/-- **Theorem 6(2), "the unit example over `ℚ(√5)` rules out any unrestricted upper bound on
`min(p, q, r)` for pairwise coprime exponents"**: for every `N` there are
pairwise coprime `p, q, r > N` (all `≥ 4`) and units `x, y, z` of `ℤ[φ]` with `x^p + y^q = z^r`
and non-torsion ratios. -/
theorem appD_unbounded_units (N : ℕ) :
    ∃ p q r : ℕ, N < p ∧ N < q ∧ N < r ∧ 4 ≤ p ∧ 4 ≤ q ∧ 4 ≤ r ∧
      Nat.Coprime p q ∧ Nat.Coprime p r ∧ Nat.Coprime q r ∧
      ∃ x y z : Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ), IsUnit x ∧ IsUnit y ∧ IsUnit z ∧
        x ^ p + y ^ q = z ^ r ∧ ∀ n : ℕ, 0 < n → x ^ n ≠ y ^ n ∧ y ^ n ≠ z ^ n ∧ x ^ n ≠ z ^ n :=
  appD_unbounded_units_proof N

/-- **Appendix D.2, pairwise-gcd bracket**: with `d₀ = [F:T] ≤ m`, `r ∤ d₀` and
`g = gcd(p, q) ≥ 8m`, the bracket is at most `2m/g + 1/2 ≤ 3/4`. -/
theorem appD_bracket (p q r d₀ m : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d₀)
    (hdm : d₀ ≤ m) (hrd : ¬ r ∣ d₀) (hg : 8 * m ≤ Nat.gcd p q) :
    (Nat.gcd p d₀ : ℝ) / p + (Nat.gcd q d₀ : ℝ) / q + (Nat.gcd r d₀ : ℝ) / r ≤
        2 * (m : ℝ) / (Nat.gcd p q) + 1 / 2 ∧
      2 * (m : ℝ) / (Nat.gcd p q) + 1 / 2 ≤ 3 / 4 :=
  appD_bracket_proof p q r d₀ m hp hq hr hd hdm hrd hg

/-- **Appendix D.2, sharpness of `r ∤ [F:T]`**: for odd `p ≥ 5`,
`2^p + 1^{2p} = (√(2^p + 1))²`, `gcd(p, 2p) = p`, and `2^p + 1` is not a square. (That
`ℚ(√(2^p + 1))` is then a quadratic field with `d₀ = 2 = r` is not part of the statement.) -/
theorem appD_pairwise_sharp (p : ℕ) (hp : 5 ≤ p) (hodd : Odd p) :
    (2 : ℝ) ^ p + 1 ^ (2 * p) = Real.sqrt (2 ^ p + 1) ^ 2 ∧ Nat.gcd p (2 * p) = p ∧
      ¬ IsSquare (2 ^ p + 1 : ℕ) :=
  appD_pairwise_sharp_proof p hp hodd

/-- **Appendix D.2, Catalan-Pillai slope**: for positive integers with
`1/p + 1/q < 1`, `1/p + 1/q ≤ 5/6`. -/
theorem appD_catalan_slope (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 :=
  appD_catalan_slope_proof p q hp hq h

/-- **Appendix D.2, Catalan-Pillai sharpness**: for `p ≥ 3`,
`2^p - 1 ≡ 7 (mod 8)` is not a square and `2^p - (√(2^p - 1))² = 1`. -/
theorem appD_catalan_sharp (p : ℕ) (hp : 3 ≤ p) :
    (2 ^ p - 1) % 8 = 7 ∧ ¬ IsSquare (2 ^ p - 1 : ℕ) ∧
      (2 : ℝ) ^ p - Real.sqrt (2 ^ p - 1) ^ 2 = 1 :=
  appD_catalan_sharp_proof p hp

/-! ## IV. Moving polynomials and factorials (Theorem 7, Section 5, Appendix E) -/

/-- **Proof of Theorem 7(1), the example**: at `d = 2` and `x(T) = T² - T`,
`T⁵ = (T + 2)x(T)² + (3T + 1)x(T) + T`. -/
theorem thm7_1_T5 {R : Type*} [CommRing R] (T : R) :
    T ^ 5 = (T + 2) * (T ^ 2 - T) ^ 2 + (3 * T + 1) * (T ^ 2 - T) + T :=
  thm7_1_T5_proof T

/-- **Proof of Theorem 7(1), (5.1)**: for a monic integral `x(T)` of
degree `d ≥ 2` and `N = d(d + 1) - 1`, `T^N = Σ_{j=0}^d f_j(T) x(T)^j` with integral `f_j` of
degree at most `d - 1`, and the top term `f_d` monic of degree `d - 1`. -/
theorem thm7_1_monic_expand (d : ℕ) (hd : 2 ≤ d) (x : ℤ[X]) (hx : x.Monic)
    (hdeg : x.natDegree = d) :
    ∃ f : Fin (d + 1) → ℤ[X], (∀ j, (f j).natDegree ≤ d - 1) ∧
      (X : ℤ[X]) ^ (d * (d + 1) - 1) = ∑ j : Fin (d + 1), f j * x ^ (j : ℕ) ∧
      (f (Fin.last d)).Monic ∧ (f (Fin.last d)).natDegree = d - 1 :=
  thm7_1_monic_expand_proof d hd x hx hdeg

/-- **Proof of Theorem 7(1), degree and congruence counts**: with
`N = d(d + 1) - 1`: `d(d - 1) + (d - 1) = d² - 1 < N`; `N - dj ≡ 1 - j (mod d - 1)`; and for
`2 ≤ j ≤ d - 1`, `N - dj - (d - j) = (d - 1)(d + 1 - j) ≥ 0`. -/
theorem thm7_1_counts (d j : ℕ) (hd : 2 ≤ d) :
    d * (d - 1) + (d - 1) = d ^ 2 - 1 ∧ d ^ 2 - 1 < d * (d + 1) - 1 ∧
      ((d : ℤ) * (d + 1) - 1 - d * j) ≡ 1 - j [ZMOD ((d : ℤ) - 1)] ∧
      (2 ≤ j → j ≤ d - 1 →
        (d : ℤ) * (d + 1) - 1 - d * j - (d - j) = ((d : ℤ) - 1) * (d + 1 - j) ∧
          0 ≤ ((d : ℤ) - 1) * (d + 1 - j)) :=
  thm7_1_counts_proof d j hd

/-- **Proof of Theorem 7(1), the limiting weight (final scalar test)**: if (1.9) held with weight
`w` on `H` in place of `d`, then along the family, where `h(x) = d log T + O(1)` and
`H = (d - 1) log T + O(1)`, dividing by `log T` gives
`(d(1 - c) - 1 - η) d ≤ (w + c + η)(d - 1)` for arbitrarily small `c = 1/(jN) > 0` and `η > 0`
(the hypothesis; the passage from the height estimates to it is not part of the statement).
Then `w ≥ d`. -/
theorem thm7_1_limit (d w : ℝ) (hd : 2 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c η : ℝ, 0 < c ∧ c < ε ∧ 0 < η ∧ η < ε ∧
      (d * (1 - c) - 1 - η) * d ≤ (w + c + η) * (d - 1)) : d ≤ w :=
  thm7_1_limit_proof d w hd h

/-- **Proof of Theorem 7(3), Chebyshev's bound**: `Σ_{p ≤ N} log p ≤ N log 4`. -/
theorem thm7_3_chebyshev (N : ℕ) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), Real.log p ≤ N * Real.log 4 :=
  thm7_3_chebyshev_proof N

/-- **Proof of Theorem 7(3), `N = o(log N!)`**. -/
theorem thm7_3_o_factorial (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ≤ ε * Real.log (N.factorial) :=
  thm7_3_o_factorial_proof ε hε

/-- **Proof of Theorem 7(3), Brocard sharpness**: if `F = ℚ(√(N! + 1))` has
`|disc F| ≤ 4(N! + 1)` (the hypothesis) then `Δ = δ_F = log|disc F|/2 ≤ (log(N! + 1) + log 4)/2`. -/
theorem thm7_3_brocard (N : ℕ) (disc : ℤ) (hd : 1 ≤ |disc|)
    (hdisc : |disc| ≤ 4 * ((N.factorial : ℤ) + 1)) :
    Real.log |(disc : ℝ)| / 2 ≤ (Real.log ((N.factorial : ℝ) + 1) + Real.log 4) / 2 :=
  thm7_3_brocard_proof N disc hd hdisc

/-- **Appendix E, (1) the specialization**: at `x = z^b`, `f₀ = A z^b`,
`f₁ = -A + B z^b`, `Y(z) = Σ_{j=0}^d f_j x^j = z^{2b}(B + Σ_{j=2}^d z^{(j-2)b} f_j)`. -/
theorem appE_specialization {R : Type*} [CommRing R] (b d : ℕ) (hd : 2 ≤ d) (A B : R)
    (f : ℕ → R[X]) (h0 : f 0 = C A * X ^ b) (h1 : f 1 = -C A + C B * X ^ b) :
    ∑ j ∈ Finset.range (d + 1), f j * (X ^ b) ^ j =
      X ^ (2 * b) * (C B + ∑ j ∈ Finset.Icc 2 d, X ^ ((j - 2) * b) * f j) :=
  appE_specialization_proof b d hd A B f h0 h1

/-- **Appendix E, (1) remainders modulo `z^m - 1`**: with `m = b + 1`,
`z^{b+j} ≡ z^{j-1} (mod z^m - 1)` for `1 ≤ j ≤ b`. -/
theorem appE_mod {R : Type*} [CommRing R] (b j : ℕ) (hj : 1 ≤ j) :
    (X ^ (b + 1) - 1 : R[X]) ∣ X ^ (b + j) - X ^ (j - 1) :=
  appE_mod_proof b j hj

/-- **Appendix E, (2) the slope count (final scalar test)**: `(d - 2) + d + 2(1 - d)/2 = d - 1`.
If (1.9) held at `c = 0` with slopes `w` on `H` and `β ≤ 0` on `Δ`, then along the family of
Appendix E (`h(x) = H = b h(z) + O(1)`, `s(S) ≤ (d - 2) b h(z) + O(1)` and
`Δ ≥ 2(b - ρ) h(z) - O(1)` from (E.2)), dividing by `h(z)` gives
`(d - 1 - η) b ≤ (d - 2) b + (w + η) b + 2β(b - ρ)` for arbitrarily small `ρ, η > 0` (the
hypothesis; the passage from the height estimates to it is not part of the statement). Then
`d - 1 ≤ (d - 2) + w + 2β`, so lowering `d` or `(1 - d)/2` by any `δ > 0` with the other fixed is
impossible. -/
theorem appE_sharp (d b w β : ℝ) (hb : 1 ≤ b) (hβ : β ≤ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ ρ η : ℝ, 0 < ρ ∧ ρ < ε ∧ 0 < η ∧ η < ε ∧
      (d - 1 - η) * b ≤ (d - 2) * b + (w + η) * b + 2 * β * (b - ρ)) :
    (d - 2) + d + 2 * ((1 - d) / 2) = d - 1 ∧ d - 1 ≤ (d - 2) + w + 2 * β ∧
      ∀ δ : ℝ, 0 < δ → ¬ (d - 1 ≤ (d - 2) + (d - δ) + 2 * ((1 - d) / 2)) ∧
        ¬ (d - 1 ≤ (d - 2) + d + 2 * ((1 - d) / 2 - δ)) :=
  appE_sharp_proof d b w β hb hβ h

end SzpiroFieldCosts
