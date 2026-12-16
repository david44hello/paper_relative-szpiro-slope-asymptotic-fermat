-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.ModEq

/-! Reciprocal gaps, Hall and Fermat estimates, elliptic doubling, and unit solutions. -/

namespace SzpiroFieldCosts

namespace Exponents

private lemma bound {p q r a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : a ≤ p) (hq : b ≤ q) (hr : c ≤ r) :
    1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) ≤ 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ) := by
  exact add_le_add (add_le_add
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp))
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hq)))
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hr))

private theorem sorted {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hs : 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) < 1) :
    1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) ≤ 41/42 := by
  have hq : 0 < q := by omega
  have hr : 0 < r := by omega
  have hp2 : 2 ≤ p := by
    by_contra! h
    rw [show p = 1 by omega, Nat.cast_one, div_one] at hs
    linarith [show (0:ℝ) ≤ 1/q by positivity, show (0:ℝ) ≤ 1/r by positivity]
  have hq3 : 3 ≤ q := by
    by_contra! h
    rw [show p = 2 by omega, show q = 2 by omega] at hs
    norm_num at hs
    linarith [show (0:ℝ) ≤ 1/r by positivity]
  by_cases hp3 : 3 ≤ p
  · have hr4 : 4 ≤ r := by
      by_contra! h
      rw [show p = 3 by omega, show q = 3 by omega, show r = 3 by omega] at hs
      norm_num at hs
    exact (bound (by decide) (by decide) (by decide) hp3 hq3 hr4).trans (by norm_num)
  by_cases hq4 : 4 ≤ q
  · have hr5 : 5 ≤ r := by
      by_contra! h
      rw [show p = 2 by omega, show q = 4 by omega, show r = 4 by omega] at hs
      norm_num at hs
    exact (bound (by decide) (by decide) (by decide) hp2 hq4 hr5).trans (by norm_num)
  have hr7 : 7 ≤ r := by
    by_contra! h
    have h' := bound (p := 2) (q := 3) (r := 6) hp hq hr (by omega) (by omega) (by omega)
    norm_num at h' hs
    exact hs.not_ge h'
  exact (bound (by decide) (by decide) (by decide) hp2 hq3 hr7).trans (by norm_num)

private theorem two_sorted {p q r : ℕ} (hp : 0 < p) (hr : 0 < r) (hpq : p ≤ q)
    (hs : 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) < 1) :
    1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) ≤ 41/42 := by
  rcases le_total q r with hqr|hrq
  · exact sorted hp hpq hqr hs
  rcases le_total p r with hpr|hrp
  · rw [add_right_comm] at hs ⊢
    exact sorted hp hpr hrq hs
  · rw [add_comm, ← add_assoc] at hs ⊢
    exact sorted hr hrp hpq hs

/-- Uniform reciprocal gap, with the maximum attained at (2,3,7). -/
private theorem reciprocal_gap {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) < 1) :
    1/42 ≤ 1 - (1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ)) := by
  rcases le_total p q with hpq|hqp
  · linarith [two_sorted hp hr hpq hs]
  · rw [add_comm (1 / (p:ℝ))] at hs ⊢
    linarith [two_sorted hq hr hqp hs]

end Exponents

namespace UnitFamily

/-- Consecutive exponents in the required three progressions. The extra multiple
of the product ensures all three quotients exceed two. -/
theorem progressions {p q r : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    ∃ a b c : ℕ, 2 < a ∧ 2 < b ∧ 2 < c ∧ a*p = b*q+1 ∧ c*r = b*q+2 := by
  obtain ⟨x, hxp, hxq⟩ := Nat.chineseRemainder hpq 1 2
  obtain ⟨y, hy, hyr⟩ := Nat.chineseRemainder (Nat.coprime_mul_iff_left.mpr ⟨hpr,hqr⟩) x 0
  let D := p*q*r
  let z := D*4+y
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have pd : p ∣ D := dvd_mul_of_dvd_left (dvd_mul_right p q) r
  have qd : q ∣ D := dvd_mul_of_dvd_left (dvd_mul_left q p) r
  have rd : r ∣ D := dvd_mul_left r (p*q)
  have hz : z ≡ y [MOD D] := Nat.ModEq.modulus_mul_add
  have hxy := ((hz.of_dvd (dvd_mul_right (p*q) r)).trans hy)
  have pa := ((hxy.of_dvd (dvd_mul_right p q)).trans hxp).symm.dvd'
  have qb := ((hxy.of_dvd (dvd_mul_left q p)).trans hxq).symm.dvd'
  have rc := Nat.modEq_zero_iff_dvd.mp ((hz.of_dvd rd).trans hyr)
  obtain ⟨a,ha⟩ := pa
  obtain ⟨b,hb⟩ := qb
  obtain ⟨c,hc⟩ := rc
  rw [Nat.mul_comm] at ha hb hc
  have pD := Nat.le_of_dvd hD pd
  have qD := Nat.le_of_dvd hD qd
  have rD := Nat.le_of_dvd hD rd
  have hz4 : 4*D ≤ z := by dsimp [z]; omega
  refine ⟨a, b, c, ?_, ?_, ?_, by omega, by omega⟩
  · by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  · by_contra! h
    have := Nat.mul_le_mul_right q h
    omega
  · by_contra! h
    have := Nat.mul_le_mul_right r h
    omega

theorem distinct {a b p q : ℕ} (ha : 2 < a)
    (h : a*p < b*q) (h' : b*q ≤ a*p + 2) : a ≠ b := by
  rintro rfl
  have hpq : p < q := lt_of_mul_lt_mul_left' h
  have := Nat.mul_le_mul_left a hpq
  rw [Nat.mul_succ] at this
  omega

open scoped goldenRatio
open Algebra

/-- Primitive unit solutions in the subring generated by the golden ratio.
Distinct positive powers of each pair encode non-torsion of their ratio. -/
theorem golden_units {p q r : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hpq : p.Coprime q) (hpr : p.Coprime r) (hqr : q.Coprime r) :
    ∃ x y z : ℤ[φ], IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ x^p + y^q = z^r ∧
      ∀ n : ℕ, 0 < n → x^n ≠ y^n ∧ y^n ≠ z^n ∧ x^n ≠ z^n := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hcb⟩ := progressions hp hq hr hpq hpr hqr
  let u : ℤ[φ] := ⟨φ, Algebra.subset_adjoin (Set.mem_singleton φ)⟩
  have sqr : u^2 = u+1 := by
    apply Subtype.ext
    change φ^2 = φ+1
    exact Real.goldenRatio_sq
  have hu : IsUnit u := isUnit_of_dvd_one ⟨u-1, by rw [mul_sub, mul_one, ← sq, sqr, add_sub_cancel_left]⟩
  have distinct_pow : ∀ {i j n : ℕ}, 0 < n → i ≠ j → (u^i)^n ≠ (u^j)^n := by
    intro i j n hn hij h
    rw [← pow_mul, ← pow_mul] at h
    have hh : φ^(i*n) = φ^(j*n) := congrArg Subtype.val h
    exact hij (Nat.eq_of_mul_eq_mul_right hn ((pow_right_strictMono₀ Real.one_lt_goldenRatio).injective hh))
  refine ⟨u^a, u^b, u^c, hu.pow _, hu.pow _, hu.pow _, ?_, ?_⟩
  · rw [← pow_mul, ← pow_mul, ← pow_mul, hab, hcb, pow_add, pow_add, pow_one,
      sqr, mul_add, mul_one]
  · intro n hn
    exact ⟨distinct_pow hn (distinct (p := q) (q := p) hb (by omega) (by omega)).symm,
      distinct_pow hn (distinct (p := q) (q := r) hb (by omega) (by omega)),
      distinct_pow hn (distinct (p := p) (q := r) ha (by omega) (by omega))⟩

/-- No common upper bound on the minimum exponent holds even for units in
the golden ratio ring, with all three pairwise ratios non-torsion. -/
theorem unbounded_units (N : ℕ) :
    ∃ p q r : ℕ, N < p ∧ N < q ∧ N < r ∧ 4 ≤ p ∧ 4 ≤ q ∧ 4 ≤ r ∧
      p.Coprime q ∧ p.Coprime r ∧ q.Coprime r ∧
      ∃ x y z : ℤ[φ], IsUnit x ∧ IsUnit y ∧ IsUnit z ∧ x^p + y^q = z^r ∧
        ∀ n : ℕ, 0 < n → x^n ≠ y^n ∧ y^n ≠ z^n ∧ x^n ≠ z^n := by
  let p := N + 4
  let q := p + 1
  let r := p * q + 1
  have hp : 4 ≤ p := by omega
  have hq : 4 ≤ q := by omega
  have hqr : q < r := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left q (by omega : 0 < p))
  have hr : 4 ≤ r := by omega
  have cpq : p.Coprime q := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have cpr : p.Coprime r := (Nat.coprime_mul_left_add_right p 1 q).mpr (Nat.coprime_one_right _)
  have cqr : q.Coprime r := (Nat.coprime_mul_right_add_right q 1 p).mpr (Nat.coprime_one_right _)
  exact ⟨p, q, r, by omega, by omega, by omega, hp, hq, hr, cpq, cpr, cqr,
    golden_units hp hq hr cpq cpr cqr⟩

end UnitFamily

public theorem thm6_1_hall_ceil_proof (T : ℕ) :
    T ≤ (T + 2) / 3 + (T + 1) / 2 + (T + 5) / 6 ∧
      (¬ 6 ∣ T → T + 1 ≤ (T + 2) / 3 + (T + 1) / 2 + (T + 5) / 6) := by
  omega

public theorem thm6_1_hall_local_proof (a b C : ℕ) :
    (if 3 * a = 2 * b ∧ 2 * b = C then 0 else 1) + min (3 * a) (min (2 * b) C) ≤
      a + b + (C + 5) / 6 := by
  split <;> omega

public theorem thm6_1_hall_six_proof (C : ℕ) : 6 * ((C + 5) / 6) - C ≤ if 6 ∣ C then 0 else 5 := by
  split <;> omega

public theorem thm6_1_hall_assembly_proof (Mx H hc U X s Δ R6 ε K : ℝ) (hε : 0 ≤ ε)
    (hM : Mx ≤ H + hc - U + Real.log 2) (hH : H ≤ (6 + ε) * (s + Δ + X) + K)
    (hX6 : 6 * X - U ≤ 5 * R6) (hXc : X ≤ hc) :
    Mx ≤ (1 + ε) * hc + 5 * R6 + (6 + ε) * (s + Δ) + K + Real.log 2 := by
  linarith [mul_le_mul_of_nonneg_left hXc hε]

public theorem thm6_2_gap_proof (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hσ : (1 : ℚ) / p + 1 / q + 1 / r < 1) :
    (1 : ℚ) / 42 ≤ 1 - (1 / p + 1 / q + 1 / r) ∧ (1 : ℚ) - (1 / 2 + 1 / 3 + 1 / 7) = 1 / 42 := by
  refine ⟨?_, by norm_num⟩
  have hσ' : 1/(p:ℝ) + 1/(q:ℝ) + 1/(r:ℝ) < 1 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hσ
  apply (Rat.cast_le (K := ℝ)).mp
  simpa using Exponents.reciprocal_gap hp hq hr hσ'

public theorem thm6_2_absorb_proof (ε η σ H s Δ K : ℝ) (hε : 0 < ε) (hη : 0 < η)
    (hηε : η ≤ ε / (42 + 41 * ε)) (hσ0 : 0 ≤ σ) (hσ : σ ≤ 41 / 42) (hH : 0 ≤ H)
    (hsΔ : 0 ≤ s + Δ) (h : H ≤ (1 + η) * (σ * H + s + Δ) + K) :
    (1 - σ) * H ≤ (1 + ε) * (s + Δ) + max K 0 / (1 - 41 * η) := by
  have he := (le_div_iff₀ (show 0 < 42 + 41 * ε by positivity)).mp hηε
  have hd : 0 < 1 - 41 * η := by
    by_contra! hn
    nlinarith
  have hfac : 1 + η ≤ (1 + ε) * (1 - 41 * η) := by linarith
  rw [← sub_le_iff_le_add', le_div_iff₀ hd]
  have _ := hσ0
  have hσ' : 0 ≤ 41 - 42 * σ := by linarith
  linarith only [mul_nonneg hσ' (mul_nonneg hη.le hH),
    mul_le_mul_of_nonneg_right hfac hsΔ, h, le_max_left K (0:ℝ), hσ0]

public theorem thm6_4_modular_proof (g d s e₂ e₃ : ℝ) (hd : d ≠ 0)
    (hgenus : g = 1 + d / 12 - e₂ / 4 - e₃ / 3 - s / 2) :
    (2 * g - 2 + s) / d = 1 / 6 - e₂ / (2 * d) - 2 * e₃ / (3 * d) := by
  rw [hgenus]
  field_simp
  ring

public theorem thm6_4_belyi_proof (g d s ram : ℝ) (hRH : 2 * g - 2 = -2 * d + ram) (hram : ram = 3 * d - s) :
    2 * g - 2 + s = d := by
  linarith

public theorem thm6_4_six_proof (ε η h X K : ℝ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε / (36 + 6 * ε))
    (hX : 0 ≤ X) (h1 : (1 / 6 - η) * h ≤ X + K) :
    h ≤ (6 + ε) * X + 6 / (1 - 6 * η) * K := by
  have he := (le_div_iff₀ (show 0 < 36 + 6 * ε by positivity)).mp hηε
  have hd : 0 < 1 - 6 * η := by
    by_contra! hn
    nlinarith
  have hfac : 6 ≤ (6 + ε) * (1 - 6 * η) := by linarith
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hd]
  linarith only [h1, mul_le_mul_of_nonneg_right hfac hX]

public theorem thm6_4_legendre_form_proof {K : Type*} [Field K] (x e₁ e₂ e₃ : K) (h : e₂ - e₁ ≠ 0) :
    (x - e₁) * (x - e₂) * (x - e₃) = (e₂ - e₁) ^ 3 * ((x - e₁) / (e₂ - e₁) *
      ((x - e₁) / (e₂ - e₁) - 1) * ((x - e₁) / (e₂ - e₁) - (e₃ - e₁) / (e₂ - e₁))) := by
  field_simp
  ring

public theorem thm6_4_doubling_proof {K : Type*} [Field K] [DecidableEq K] (lam u v : K)
    (h2 : (2 : K) ≠ 0) (hP : v ^ 2 = u * (u - 1) * (u - lam)) (hv : v ≠ 0) :
    (legendreCurve lam).toAffine.addX u u ((legendreCurve lam).toAffine.slope u u v v) =
      (u ^ 2 - lam) ^ 2 / (4 * u * (u - 1) * (u - lam)) := by
  have hd : v ≠ -v := by
    intro heq
    apply mul_ne_zero h2 hv
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
    exact heq
  rw [WeierstrassCurve.Affine.slope_of_Y_ne' (W := (legendreCurve lam).toAffine)
    (x₂ := u) (y₁ := v) (y₂ := v) (by simpa [legendreCurve] using hd)]
  simp only [WeierstrassCurve.Affine.addX, legendreCurve, zero_mul, sub_zero, add_zero,
    sub_neg_eq_add, ← two_mul v]
  rw [show 4 * u * (u - 1) * (u - lam) = (2*v)^2 by rw [mul_pow, hP]; ring]
  have h2v : 2 * v ≠ 0 := mul_ne_zero h2 hv
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero 2 h2v)).mpr
  rw [sub_mul, sub_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h2v)]
  rw [mul_pow, hP]
  ring

public theorem thm6_4_iterate_proof (a : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ j, a (j + 1) ≤ 4 * a j + K)
    (j : ℕ) :
    a j / 4 ^ j ≤ a 0 + K / 3 := by
  have hstrong : a j + K / 3 ≤ 4 ^ j * (a 0 + K / 3) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      linarith [h j]
  rw [div_le_iff₀ (by positivity), mul_comm]
  linarith

public theorem appD_unit_proof (p q r : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ∃ t e₁ e₂ e₃ : ℕ, 0 < t ∧ p * e₁ = t + 1 ∧ q * e₂ = t ∧ r * e₃ = t + 2 ∧
      e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
      (Real.goldenRatio ^ e₁) ^ p + (Real.goldenRatio ^ e₂) ^ q = (Real.goldenRatio ^ e₃) ^ r := by
  obtain ⟨a,b,c,ha,hb,_,hab,hcb⟩ := UnitFamily.progressions hp hq hr hpq hpr hqr
  refine ⟨b*q, a, b, c, Nat.mul_pos (by omega) (by omega), by rw [Nat.mul_comm, hab],
    Nat.mul_comm _ _, by rw [Nat.mul_comm, hcb], ?_, ?_, ?_, ?_⟩
  · exact (UnitFamily.distinct (p := q) (q := p) hb (by omega) (by omega)).symm
  · exact UnitFamily.distinct (p := p) (q := r) ha (by omega) (by omega)
  · exact UnitFamily.distinct (p := q) (q := r) hb (by omega) (by omega)
  · rw [← pow_mul, ← pow_mul, ← pow_mul, hab, hcb, pow_add, pow_add, pow_one,
      Real.goldenRatio_sq, mul_add, mul_one]

public theorem appD_unit_ring_proof (p q r : ℕ) (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hpq : Nat.Coprime p q) (hpr : Nat.Coprime p r) (hqr : Nat.Coprime q r) :
    ∃ x y z : Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ), IsUnit x ∧ IsUnit y ∧ IsUnit z ∧
      x ^ p + y ^ q = z ^ r ∧ ∀ n : ℕ, 0 < n → x ^ n ≠ y ^ n ∧ y ^ n ≠ z ^ n ∧ x ^ n ≠ z ^ n := by
  exact UnitFamily.golden_units hp hq hr hpq hpr hqr

public theorem appD_unbounded_units_proof (N : ℕ) :
    ∃ p q r : ℕ, N < p ∧ N < q ∧ N < r ∧ 4 ≤ p ∧ 4 ≤ q ∧ 4 ≤ r ∧
      Nat.Coprime p q ∧ Nat.Coprime p r ∧ Nat.Coprime q r ∧
      ∃ x y z : Algebra.adjoin ℤ ({Real.goldenRatio} : Set ℝ), IsUnit x ∧ IsUnit y ∧ IsUnit z ∧
        x ^ p + y ^ q = z ^ r ∧ ∀ n : ℕ, 0 < n → x ^ n ≠ y ^ n ∧ y ^ n ≠ z ^ n ∧ x ^ n ≠ z ^ n := by
  exact UnitFamily.unbounded_units N

end SzpiroFieldCosts
