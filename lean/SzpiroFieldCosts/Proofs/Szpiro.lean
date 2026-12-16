-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Local minimality, valuation sums, and relative discriminant coefficients. -/

namespace SzpiroFieldCosts

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero

namespace LocalBounds

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "ν" => valuation K (maximalIdeal R)

private theorem lift_coefficient {x : K} (hx : ν x ≤ 1) :
    ∃ y : R, algebraMap R K y = x := by
  apply mem_integers_of_valuation_le_one K x
  intro v
  have hv : v = maximalIdeal R := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    exact IsLocalRing.eq_maximalIdeal v.isMaximal
  rwa [hv]

private theorem short_integral (W : WeierstrassCurve K) [W.IsShortNF]
    (h₄ : ν W.c₄ ≤ ν 48) (h₆ : ν W.c₆ ≤ ν 864)
    (hne₄ : 0 < ν 48) (hne₆ : 0 < ν 864) : W.IsIntegral R := by
  rw [W.c₄_of_isShortNF, Valuation.map_mul, Valuation.map_neg] at h₄
  rw [W.c₆_of_isShortNF, Valuation.map_mul, Valuation.map_neg] at h₆
  refine isIntegral_of_exists_lift R ⟨0, by simp⟩ ⟨0, by simp⟩ ⟨0, by simp⟩
    (lift_coefficient ?_) (lift_coefficient ?_)
  · exact (mul_le_mul_iff_right₀ hne₄).mp (by rwa [mul_one])
  · exact (mul_le_mul_iff_right₀ hne₆).mp (by rwa [mul_one])

/-- A minimal equation cannot be shortened and divided by a uniformizer.
The two denominator orders allow residual characteristics two and three. -/
private theorem short_minimal [CharZero K] (W : WeierstrassCurve K)
    [W.IsMinimal R] [W.IsElliptic] (a b s t : ℕ)
    (h₄ : ν W.c₄ ≤ exp (-(a : ℤ))) (h₆ : ν W.c₆ ≤ exp (-(b : ℤ)))
    (hs : ν 48 = exp (-(s : ℤ))) (ht : ν 864 = exp (-(t : ℤ))) :
    a < 4 + s ∨ b < 6 + t := by
  by_contra! hab
  let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
  let _ : Invertible (3 : K) := invertibleOfNonzero (by norm_num)
  obtain ⟨π, hπ⟩ := valuation_exists_uniformizer K (maximalIdeal R)
  have hn : π ≠ 0 := (Valuation.ne_zero_iff ν).mp (hπ.trans_ne exp_ne_zero)
  let scale : VariableChange K := ⟨Units.mk0 π hn, 0, 0, 0⟩
  let change := scale * W.toShortNF
  have hu : (change.u : K) = π := by
    simp [change, scale, VariableChange.mul_def, toShortNF, toCharNeTwoNF]
  have hi : ν (change.u⁻¹ : Kˣ) = exp (1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, hu, Valuation.map_inv, hπ, exp_neg, inv_inv]
  have hshort : (change • W).IsShortNF := by
    rw [show change = scale * W.toShortNF from rfl, mul_smul]
    constructor <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, scale]
  have hint : (change • W).IsIntegral R := by
    apply short_integral _ _ _ (hs.symm ▸ exp_pos) (ht.symm ▸ exp_pos)
    · rw [variableChange_c₄, Valuation.map_mul, Valuation.map_pow, hi, hs]
      refine (mul_le_mul_of_nonneg_left h₄ zero_le).trans ?_
      rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
      omega
    · rw [variableChange_c₆, Valuation.map_mul, Valuation.map_pow, hi, ht]
      refine (mul_le_mul_of_nonneg_left h₆ zero_le).trans ?_
      rw [← exp_nsmul, ← exp_add, exp_le_exp, nsmul_eq_mul]
      omega
  have hlt : valuation_Δ_aux R ((1 : VariableChange K) • W) <
      valuation_Δ_aux R (change • W) := by
    rw [one_smul, Subtype.mk_lt_mk]
    rw [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral,
      variableChange_Δ, Valuation.map_mul, Valuation.map_pow, hi, ← exp_nsmul]
    have hd : 0 < ν W.Δ := by
      exact lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff ν).mpr W.Δ'.ne_zero).symm
    exact lt_mul_of_one_lt_left hd (by rw [← exp_zero, exp_lt_exp, nsmul_eq_mul]; decide)
  exact hlt.not_ge (IsMinimal.val_Δ_maximal (R := R) (W := W) |>.2 hint hlt.le)

private theorem factor_order (e s k n m : ℕ)
    (he : ν 6 = exp (-(e : ℤ))) (hs : ν (n : K) = exp (-(s : ℤ)))
    (hfac : 6 ^ k = n * m) : s ≤ k * e := by
  have hm : ν (m : K) ≤ 1 := by
    simpa using valuation_le_one (K := K) (maximalIdeal R) (m : R)
  have hp : ν ((6 : K) ^ k) ≤ ν (n : K) := by
    rw [show (6 : K) ^ k = (n : K) * m by simpa using congrArg (Nat.cast (R := K)) hfac, Valuation.map_mul]
    exact mul_le_of_le_one_right zero_le hm
  rw [Valuation.map_pow, he, hs, ← exp_nsmul, exp_le_exp, nsmul_eq_mul,
    mul_neg, neg_le_neg_iff] at hp
  exact_mod_cast hp

/-- Local valuation bound including an explicit error above 2 and 3.
The conductor input only concerns the reduction type away from those primes. -/
private theorem local_bound [CharZero K] (W : WeierstrassCurve K)
    [W.IsMinimal R] [W.IsElliptic] (a b c e s t l f : ℕ)
    (h₄ : ν W.c₄ = exp (-(a : ℤ))) (h₆ : ν W.c₆ = exp (-(b : ℤ)))
    (hc : ν W.Δ = exp (-(c : ℤ))) (he : ν 6 = exp (-(e : ℤ)))
    (hs : ν 48 = exp (-(s : ℤ))) (ht : ν 864 = exp (-(t : ℤ)))
    (hl : ν 1728 = exp (-(l : ℤ)))
    (hbad : e = 0 → ¬W.HasGoodReduction R → 1 ≤ f)
    (hadd : e = 0 → W.HasAdditiveReduction R → 2 ≤ f) :
    (if 3*a = 2*b ∧ 2*b = c+l then 0 else 1) +
      min (3*a) (min (2*b) (c+l)) ≤ a + b + f + 4*e := by
  have hmin := short_minimal W a b s t h₄.le h₆.le hs ht
  have h48 := factor_order e s 4 48 27 he (by simpa using hs) (by decide)
  have h864 := factor_order e t 5 864 9 he (by simpa using ht) (by decide)
  have h1728 := factor_order e l 6 1728 27 he (by simpa using hl) (by decide)
  have hb : 0 < c → ν W.Δ < 1 := by
    intro h
    rw [hc, ← exp_zero, exp_lt_exp]
    omega
  have hba : e = 0 → 0 < c → 1 ≤ f :=
    fun hz hp => hbad hz fun hg => (hb hp).ne hg.goodReduction
  have had : e = 0 → 0 < c → 0 < a → 2 ≤ f := by
    intro hz hp ha
    refine hadd hz ⟨hb hp, ?_⟩
    rw [h₄, ← exp_zero, exp_lt_exp]
    omega
  split <;> omega

private theorem repr_of_nonzero {x : K} (hn : x ≠ 0) (h : ν x ≤ 1) :
    ν x = exp (-(((-log (ν x)).toNat : ℕ) : ℤ)) := by
  have hne := (Valuation.ne_zero_iff ν).mpr hn
  have hv : log (ν x) ≤ 0 := (log_le_iff_le_exp hne).mpr (by rwa [exp_zero])
  rw [Int.toNat_of_nonneg (neg_nonneg.mpr hv), neg_neg, exp_log hne]

private theorem contact_order (W : WeierstrassCurve K) {x : K} {a c l : ℕ} (n : ℕ)
    (hx : ν x = exp (-(a : ℤ))) (hc : ν W.Δ = exp (-(c : ℤ)))
    (hl : ν 1728 = exp (-(l : ℤ))) :
    ν (x ^ n / (1728 * W.Δ)) = 1 ↔ n*a = c+l := by
  rw [div_eq_mul_inv, Valuation.map_mul, Valuation.map_inv, Valuation.map_mul,
    Valuation.map_pow, hx, hc, hl, ← exp_nsmul, ← exp_add, ← exp_neg,
    ← exp_add, nsmul_eq_mul, ← exp_zero (M := ℤ), exp_inj]
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_mul, Nat.cast_add, mul_neg]
  omega

/-- For a minimal equation the indicator of contact by the normalized j-invariant
and the common valuation have an explicit conductor bound. The orders of the
invariants and of 6 and 1728 are taken in the discrete valuation ring itself. -/
private theorem normalized_j [CharZero K] (W : WeierstrassCurve K)
    [W.IsMinimal R] [W.IsElliptic] (hj : W.j ≠ 0) (hj' : W.j ≠ 1728)
    (f : ℕ) (hbad : ν 6 = 1 → ¬W.HasGoodReduction R → 1 ≤ f)
    (hadd : ν 6 = 1 → W.HasAdditiveReduction R → 2 ≤ f) :
    let ord := fun x : K => (-log (ν x)).toNat
    let x := W.j / 1728
    (if ν x = 1 ∧ ν (x-1) = 1 then 0 else 1) +
      min (3 * ord W.c₄) (min (2 * ord W.c₆) (ord W.Δ + ord 1728))
        ≤ ord W.c₄ + ord W.c₆ + f + 4 * ord 6 := by
  have hd : W.Δ ≠ 0 := W.Δ'.ne_zero
  have h4n : W.c₄ ≠ 0 := mt W.j_eq_zero hj
  have h6n : W.c₆ ≠ 0 := by
    intro h
    have h' := W.c_relation
    rw [h, zero_pow (by decide : 2 ≠ 0), sub_zero] at h'
    apply hj'
    rw [j_eq, ← h', mul_comm (1728 : K), inv_mul_cancel_left₀ hd]
  have h₄ := repr_of_nonzero (R := R) h4n (by
    rw [← integralModel_c₄_eq R W]
    exact valuation_le_one _ _)
  have h₆ := repr_of_nonzero (R := R) h6n (by
    rw [← integralModel_c₆_eq R W]
    exact valuation_le_one _ _)
  have hc := repr_of_nonzero (R := R) hd (by
    rw [← integralModel_Δ_eq R W]
    exact valuation_le_one _ _)
  have leN (n : ℕ) : ν (n : K) ≤ 1 := by
    simpa using valuation_le_one (K := K) (maximalIdeal R) (n : R)
  have he := repr_of_nonzero (R := R) (by norm_num : (6 : K) ≠ 0)
    (by simpa using leN 6)
  have hs := repr_of_nonzero (R := R) (by norm_num : (48 : K) ≠ 0)
    (by simpa using leN 48)
  have ht := repr_of_nonzero (R := R) (by norm_num : (864 : K) ≠ 0)
    (by simpa using leN 864)
  have hl := repr_of_nonzero (R := R) (by norm_num : (1728 : K) ≠ 0)
    (by simpa using leN 1728)
  have hx : W.j / 1728 = W.c₄ ^ 3 / (1728 * W.Δ) := by
    rw [j_eq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ac_rfl
  have hx' : W.j / 1728 - 1 = W.c₆ ^ 2 / (1728 * W.Δ) := by
    rw [hx, div_sub_one (mul_ne_zero (by norm_num) hd)]
    congr 1
    rw [W.c_relation, sub_sub_cancel]
  have res := local_bound W _ _ _ _ _ _ _ f h₄ h₆ hc he hs ht hl
    (fun hz => hbad (he.trans (by rw [hz]; simp)))
    (fun hz => hadd (he.trans (by rw [hz]; simp)))
  have hA := contact_order W 3 h₄ hc hl
  have hB := contact_order W 2 h₆ hc hl
  rw [← hx] at hA
  rw [← hx'] at hB
  dsimp only
  simp only [hA, hB]
  split <;> split at res <;> omega

/-- For the exceptional j-invariants the discriminant order alone is controlled
by the additive conductor bound and an explicit error supported above six. -/
private theorem exceptional_j [CharZero K] (W : WeierstrassCurve K)
    [W.IsMinimal R] [W.IsElliptic] (hj : W.j = 0 ∨ W.j = 1728) (f : ℕ)
    (hadd : ν 6 = 1 → W.HasAdditiveReduction R → 2 ≤ f) :
    (-log (ν W.Δ)).toNat ≤ 6*f + 23*(-log (ν 6)).toNat := by
  have hd : W.Δ ≠ 0 := W.Δ'.ne_zero
  have hc := repr_of_nonzero (R := R) hd (by
    rw [← integralModel_Δ_eq R W]
    exact valuation_le_one _ _)
  have leN (n : ℕ) : ν (n : K) ≤ 1 := by
    simpa using valuation_le_one (K := K) (maximalIdeal R) (n : R)
  have he := repr_of_nonzero (R := R) (by norm_num : (6 : K) ≠ 0)
    (by simpa using leN 6)
  have hs := repr_of_nonzero (R := R) (by norm_num : (48 : K) ≠ 0)
    (by simpa using leN 48)
  have ht := repr_of_nonzero (R := R) (by norm_num : (864 : K) ≠ 0)
    (by simpa using leN 864)
  have hl := repr_of_nonzero (R := R) (by norm_num : (1728 : K) ≠ 0)
    (by simpa using leN 1728)
  let ord := fun x : K => (-log (ν x)).toNat
  have h48 := factor_order _ (ord 48) 4 48 27 he (by simpa [ord] using hs) (by decide)
  have h864 := factor_order _ (ord 864) 5 864 9 he (by simpa [ord] using ht) (by decide)
  have hdpos : 0 < ord W.Δ → ν W.Δ < 1 := by
    intro h
    rw [hc, exp_lt_one_iff]
    exact neg_neg_of_pos (by exact_mod_cast h)
  have hne := mul_ne_zero (by norm_num : (1728 : K) ≠ 0) hd
  rcases hj with hj | hj
  · have hz := W.j_eq_zero_iff.mp hj
    have hrel := W.c_relation
    rw [hz, zero_pow (by decide : 3 ≠ 0), zero_sub] at hrel
    have h6n : W.c₆ ≠ 0 := by
      intro h
      apply hne
      rw [hrel, h, zero_pow (by decide : 2 ≠ 0), neg_zero]
    have h₆ := repr_of_nonzero (R := R) h6n (by
      rw [← integralModel_c₆_eq R W]
      exact valuation_le_one _ _)
    have hmin := short_minimal W (4+ord 48) _ _ _ (by rw [hz, map_zero]; exact zero_le)
      h₆.le hs ht
    have hval := congrArg ν hrel
    rw [Valuation.map_mul, Valuation.map_neg, Valuation.map_pow, hl, hc, h₆, ← exp_add,
      ← exp_nsmul, exp_inj, nsmul_eq_mul] at hval
    have hf : ord 6 = 0 → 0 < ord W.Δ → 2 ≤ f := by
      intro he' hp
      refine hadd (he.trans (by change exp (-(ord 6 : ℤ)) = 1; simp [he'])) ⟨hdpos hp, ?_⟩
      rw [hz, map_zero]
      exact zero_lt_one
    dsimp [ord] at *
    omega
  · have hrel : 1728 * W.Δ = W.c₄ ^ 3 := by
      rw [← hj, j_eq]
      field_simp
    have hz : W.c₆ = 0 := by
      have heq := W.c_relation
      rw [hrel] at heq
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp (by linear_combination heq)
    have h4n : W.c₄ ≠ 0 := by
      intro h
      exact hne (hrel.trans (by rw [h, zero_pow (by decide : 3 ≠ 0)]))
    have h₄ := repr_of_nonzero (R := R) h4n (by
      rw [← integralModel_c₄_eq R W]
      exact valuation_le_one _ _)
    have hmin := short_minimal W _ (6+ord 864) _ _ h₄.le
      (by rw [hz, map_zero]; exact zero_le) hs ht
    have hval := congrArg ν hrel
    rw [Valuation.map_mul, Valuation.map_pow, hl, hc, h₄, ← exp_add,
      ← exp_nsmul, exp_inj, nsmul_eq_mul] at hval
    have hf : ord 6 = 0 → 0 < ord W.Δ → 2 ≤ f := by
      intro he' hp
      refine hadd (he.trans (by change exp (-(ord 6 : ℤ)) = 1; simp [he'])) ⟨hdpos hp, ?_⟩
      rw [h₄, exp_lt_one_iff]
      dsimp [ord] at hp
      omega
    dsimp [ord] at *
    omega

end LocalBounds

namespace LocalBounds

/-- Absorb the common minimum and the two product-formula bounds into the
three-marked line estimate at the exact tolerance. The variable penalty can be
the full discriminant, half the discriminant, or the penalty on a fixed locus. -/
private theorem absorb (xHeight common marks sum4 sum6 conductor small penalty err cost ε : ℝ)
    (ht : 0 ≤ common) (hε : 0 ≤ ε)
    (hlocal : marks + common ≤ sum4 + sum6 + conductor + 4 * small)
    (hA : 3 * sum4 ≤ xHeight + common)
    (hB : 2 * sum6 ≤ xHeight + common + err)
    (hline : xHeight ≤ (1 + ε / (36 + 5 * ε)) * (marks + penalty) + cost) :
    xHeight + common ≤ (6 + ε) * (conductor + penalty + 4 * small + err / 2)
      + (6 + 5 * ε / 6) * cost := by
  have hs : 6 * (marks + common) ≤ 5 * (xHeight + common) +
      6 * (conductor + 4 * small + err / 2) := by linarith
  have hd : 0 < 36 + 5 * ε := by positivity
  have hp : (36 + 5 * ε) * xHeight ≤ (36 + 6 * ε) * (marks + penalty) + (36 + 5 * ε) * cost := by
    refine (mul_le_mul_of_nonneg_left hline hd.le).trans_eq ?_
    field_simp
    ring
  linarith only [hp, mul_le_mul_of_nonneg_left hs (show 0 ≤ 6 + ε by positivity),
    mul_nonneg hε ht]

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum WithZero

/-- Local-to-global transfer for any finite collection of minimal models.
The product formula estimates and the three-marked line estimate are inputs.
The sum over primes dividing six remains explicit. -/
private theorem weighted {ι K : Type*} [Field K] [CharZero K]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    [∀ i, IsDiscreteValuationRing (R i)] [∀ i, Algebra (R i) K] [∀ i, IsFractionRing (R i) K]
    (W : ι → WeierstrassCurve K) [∀ i, (W i).IsMinimal (R i)] [∀ i, (W i).IsElliptic]
    (S : Finset ι) (weight : ι → ℝ) (f : ι → ℕ)
    (xHeight penalty err cost ε : ℝ)
    (hw : ∀ i ∈ S, 0 ≤ weight i) (hε : 0 ≤ ε)
    (hj : ∀ i ∈ S, (W i).j ≠ 0 ∧ (W i).j ≠ 1728) :
    let val := fun i => valuation K (maximalIdeal (R i))
    let ord := fun i (x : K) => (-log (val i x)).toNat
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
      4 * (∑ i ∈ S, weight i * ord i 6) + err / 2) + (6 + 5 * ε / 6) * cost := by
  intro val ord common marks hbad hadd hA hB hline
  refine absorb _ _ _ _ _ _ _ _ _ _ _ ?_ hε ?_ hA hB hline
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Nat.cast_nonneg _)
  · unfold marks common
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := normalized_j (R := R i) (W i) (hj i hi).1 (hj i hi).2 (f i) (hbad i hi) (hadd i hi)
    have h' := Nat.cast_le (α := ℝ) |>.mpr h
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    convert mul_le_mul_of_nonneg_left h' (hw i hi) using 1 <;> ring

end LocalBounds

public theorem lem4_1_local_proof (a b c f : ℕ) (hadd : 0 < a → 0 < c → f = 2) (hbad : 0 < c → 1 ≤ f)
    (hmin : ¬ (4 ≤ a ∧ 6 ≤ b)) :
    (if 3 * a = 2 * b ∧ 2 * b = c then 0 else 1) + min (3 * a) (min (2 * b) c) ≤
      a + b + f := by
  split <;> omega

public theorem lem4_1_check_proof : ∀ t : ℕ, 1 ≤ t → t < 12 → t - 1 ≤ (t + 2) / 3 + (t + 1) / 2 := by
  intro t ht ht'
  omega

public theorem lem4_1_local_weierstrass_proof {R K : Type*} [CommRing R] [IsDomain R]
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
          (IsDiscreteValuationRing.maximalIdeal R) 6)).toNat := by
  exact LocalBounds.normalized_j (R := R) W hj hj' f hbad hadd

public theorem thm5_sum_proof {ι : Type*} (s : Finset ι) (ω r t a b f : ι → ℝ) (Hs C : ℝ)
    (hω : ∀ v ∈ s, 0 ≤ ω v) (hloc : ∀ v ∈ s, r v + t v ≤ a v + b v + f v)
    (hA : ∑ v ∈ s, ω v * (3 * a v) ≤ Hs) (hB : ∑ v ∈ s, ω v * (2 * b v) ≤ Hs + Real.log 2)
    (hC : ∑ v ∈ s, ω v * f v = C) :
    ∑ v ∈ s, ω v * (r v + t v) ≤ 5 / 6 * Hs + C + Real.log 2 / 2 := by
  have hs := Finset.sum_le_sum (s := s) fun v hv =>
    mul_le_mul_of_nonneg_left (hloc v hv) (hω v hv)
  simp only [mul_add, Finset.sum_add_distrib] at hs ⊢
  simp only [mul_left_comm (ω _), ← Finset.mul_sum] at hA hB
  linarith

public theorem thm5_eta_proof (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε / (36 + 5 * ε)) :
    6 * (1 + η) / (1 - 5 * η) ≤ 6 + ε := by
  have h := (le_div_iff₀ (show 0 < 36 + 5 * ε by positivity)).mp hηε
  have hd : 0 < 1 - 5 * η := by
    by_contra! he
    nlinarith
  apply (div_le_iff₀ hd).mpr
  linarith

public theorem thm5_absorb_proof (ε η Hs C Δ b₀ K : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / (36 + 5 * ε)) (hC : 0 ≤ C) (hΔ : 0 ≤ Δ) (hb₀ : 0 ≤ b₀)
    (h : Hs ≤ (1 + η) * (5 / 6 * Hs + C + b₀ * Δ) + K) :
    Hs ≤ (6 + ε) * (C + b₀ * Δ) + 6 / (1 - 5 * η) * K := by
  have hd : 0 < 1 - 5 * η := by
    have h' := (le_div_iff₀ (show 0 < 36 + 5 * ε by positivity)).mp hηε
    by_contra! he
    nlinarith
  have hcf := thm5_eta_proof ε η hε hη hηε
  have hbase : 0 ≤ C + b₀ * Δ := by positivity
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right hcf hbase) _)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ hd).mpr
  linarith

public theorem thm5_generic_proof (ε C Δ m n : ℝ) (hε : 0 < ε) (hΔ : 0 ≤ Δ) :
    (6 + ε) * (C + 1 / 2 * Δ) ≤ (6 + ε) * C + (3 + ε) * Δ ∧ min 1 (m / (2 * n)) ≤ 1 := by
  exact ⟨by nlinarith, min_le_left _ _⟩

public theorem thm5_exceptional_j_proof {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [CharZero K]
    (W : WeierstrassCurve K) [W.IsMinimal R] [W.IsElliptic] (hj : W.j = 0 ∨ W.j = 1728)
    (f : ℕ)
    (hadd : IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) 6 = 1 → W.HasAdditiveReduction R → 2 ≤ f) :
    (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) W.Δ)).toNat ≤
      6 * f + 23 * (-WithZero.log (IsDedekindDomain.HeightOneSpectrum.valuation K
        (IsDiscreteValuationRing.maximalIdeal R) 6)).toNat := by
  exact LocalBounds.exceptional_j (R := R) W hj f hadd

public theorem thm5_transfer_proof {ι K : Type*} [Field K] [CharZero K]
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
      4 * (∑ i ∈ S, weight i * ord i 6) + err / 2) + (6 + 5 * ε / 6) * cost := by
  exact LocalBounds.weighted R W S weight f xHeight penalty err cost ε hw hε hj

end SzpiroFieldCosts
