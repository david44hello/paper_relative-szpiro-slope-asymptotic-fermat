-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.LinearCombination

/-! Endpoint families, principal units, and sharp exponent restrictions. -/

namespace SzpiroFieldCosts

public theorem appD_legendre_proof {K : Type*} [Field K] (lam : K) :
    (legendreCurve lam).Δ = 16 * lam ^ 2 * (1 - lam) ^ 2 ∧
      (legendreCurve lam).c₄ = 16 * (1 - lam + lam ^ 2) ∧
      (legendreCurve lam).c₄ ^ 3 / (legendreCurve lam).Δ =
        256 * (1 - lam + lam ^ 2) ^ 3 / (lam ^ 2 * (1 - lam) ^ 2) := by
  have hΔ : (legendreCurve lam).Δ = 16 * lam ^ 2 * (1 - lam) ^ 2 := by
    simp only [legendreCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc : (legendreCurve lam).c₄ = 16 * (1 - lam + lam ^ 2) := by
    simp only [legendreCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨hΔ, hc, ?_⟩
  rw [hΔ, hc, mul_assoc, mul_pow, show (16 : K)^3 = 16 * 256 by ring, mul_assoc]
  by_cases h : (16 : K) = 0
  · have h' : (256 : K) = 0 := by rw [show (256 : K) = 16 ^ 2 by ring, h]; simp
    simp [h, h']
  exact mul_div_mul_left _ _ h

public theorem appD_isogenous_proof {K : Type*} [Field K] (lam : K) :
    (isogenousCurve lam).Δ = 256 * lam * (1 - lam) ^ 4 ∧
      (isogenousCurve lam).c₄ = 16 * (1 + 14 * lam + lam ^ 2) ∧
      (isogenousCurve lam).c₄ ^ 3 / (isogenousCurve lam).Δ =
        16 * (1 + 14 * lam + lam ^ 2) ^ 3 / (lam * (1 - lam) ^ 4) := by
  have hΔ : (isogenousCurve lam).Δ = 256 * lam * (1 - lam) ^ 4 := by
    simp only [isogenousCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc : (isogenousCurve lam).c₄ = 16 * (1 + 14 * lam + lam ^ 2) := by
    simp only [isogenousCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  refine ⟨hΔ, hc, ?_⟩
  rw [hΔ, hc, mul_assoc, mul_pow, show (16 : K)^3 = 256 * 16 by ring, mul_assoc]
  by_cases h : (256 : K) = 0
  · have h' : (16 : K) = 0 := by
      rw [show (256 : K) = 16 ^ 2 by ring] at h
      exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
    simp [h, h']
  exact mul_div_mul_left _ _ h

public theorem appD_principal_unit_proof (l U r₀ : ℕ) (hl : l.Prime) (hodd : Odd l)
    (hU : U % l ^ 2 = (1 + l) % l ^ 2) :
    padicValNat l (U ^ (l ^ r₀) - 1) = r₀ + 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have h2 := hl.two_le
  have hlt : 1+l < l^2 := by nlinarith
  rw [Nat.mod_eq_of_lt hlt] at hU
  have heq : U = 1+l+l^2*(U/l^2) := by rw [← hU]; exact (Nat.mod_add_div _ _).symm
  have hU1 : 1 < U := by omega
  have hsub : U - 1 = l + l^2*(U/l^2) := by omega
  have hld : l ∣ U - 1 := by
    rw [hsub]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_pow_self l (by decide)) _)
  have hnu : ¬l ∣ U := by
    intro h
    have hs := Nat.dvd_sub h hld
    rw [show U - (U-1) = 1 by omega] at hs
    exact hl.not_dvd_one hs
  have hnv : ¬l^2 ∣ U - 1 := by
    intro h
    have hs := Nat.dvd_sub h (dvd_mul_right (l^2) (U/l^2))
    rw [hsub, Nat.add_sub_cancel] at hs
    have := Nat.le_of_dvd hl.pos hs
    omega
  have hval : padicValNat l (U - 1) = 1 := by
    have hng := mt (padicValNat_dvd_iff_le (p := l) (n := 2) (Nat.sub_ne_zero_of_lt hU1)).mpr hnv
    have hlow := one_le_padicValNat_of_dvd (Nat.sub_ne_zero_of_lt hU1) hld
    omega
  simpa [hval, padicValNat.prime_pow, add_comm] using
    padicValNat.pow_sub_pow hodd hU1 hld hnu (pow_ne_zero r₀ hl.ne_zero)

public theorem appD_double_root_proof {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 2 ≤ m) :
    ((m : K) / ((m : K) - 1)) ^ m - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) *
        ((m : K) / ((m : K) - 1) - 1) = 0 ∧
      (m : K) * ((m : K) / ((m : K) - 1)) ^ (m - 1) - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) = 0 ∧
      (m : K) * ((m : K) - 1) * ((m : K) / ((m : K) - 1)) ^ (m - 2) ≠ 0 ∧
      ∀ X : K, X ^ m - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) * (X - 1) = 0 →
        (m : K) * X ^ (m - 1) - (m : K) ^ m / ((m : K) - 1) ^ (m - 1) = 0 →
        X = (m : K) / ((m : K) - 1) := by
  have hn : (m:K) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hs : (m:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hs' (x : K) : x^(m-1)*x = x^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hT := div_ne_zero (pow_ne_zero m hn) (pow_ne_zero (m-1) hs)
  refine ⟨?_, ?_, mul_ne_zero (mul_ne_zero hn hs) (pow_ne_zero _ (div_ne_zero hn hs)), ?_⟩
  · rw [div_pow, ← hs' ((m:K)-1)]
    field_simp
    ring
  · rw [div_pow, ← hs' (m:K)]
    field_simp
    ring
  · intro X hx hx'
    apply (eq_div_iff hs).mpr
    apply mul_left_cancel₀ hT
    rw [sub_eq_zero] at hx hx'
    have hh : X^m * m = (m:K)^m / ((m:K)-1)^(m-1) * X := by
      rw [← hx', ← hs' X]
      ring
    rw [hx] at hh
    linear_combination hh

public theorem appD_m2_symmetry_proof {K : Type*} [Field K] (X : K) (hX : X - 1 ≠ 0) :
    (X / (X - 1)) ^ 2 / (X / (X - 1) - 1) = X ^ 2 / (X - 1) := by
  have h : X / (X - 1) - 1 = 1 / (X - 1) := by
    field_simp
    ring
  rw [h]
  field_simp

public theorem appD_bracket_proof (p q r d₀ m : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd : 0 < d₀)
    (hdm : d₀ ≤ m) (hrd : ¬ r ∣ d₀) (hg : 8 * m ≤ Nat.gcd p q) :
    (Nat.gcd p d₀ : ℝ) / p + (Nat.gcd q d₀ : ℝ) / q + (Nat.gcd r d₀ : ℝ) / r ≤
        2 * (m : ℝ) / (Nat.gcd p q) + 1 / 2 ∧
      2 * (m : ℝ) / (Nat.gcd p q) + 1 / 2 ≤ 3 / 4 := by
  have hgp := Nat.le_of_dvd hp (Nat.gcd_dvd_left p q)
  have hgq := Nat.le_of_dvd hq (Nat.gcd_dvd_right p q)
  have hgp0 : 0 < (Nat.gcd p q : ℝ) := by exact_mod_cast (by omega : 0 < Nat.gcd p q)
  have frac (n : ℕ) (hn : Nat.gcd p q ≤ n) :
      (Nat.gcd n d₀ : ℝ) / n ≤ (m:ℝ) / Nat.gcd p q := by
    have hnm := (Nat.le_of_dvd hd (Nat.gcd_dvd_right n d₀)).trans hdm
    exact div_le_div₀ (by positivity) (by exact_mod_cast hnm) hgp0 (by exact_mod_cast hn)
  have hhalf : 2 * Nat.gcd r d₀ ≤ r := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left r d₀
    have hk' : k ≠ 1 := by
      intro h
      rw [h, mul_one] at hk
      exact hrd (hk.symm ▸ Nat.gcd_dvd_right r d₀)
    have hk0 : k ≠ 0 := by intro h; simp [h, hr.ne'] at hk
    exact (Nat.mul_le_mul_right _ (by omega : 2 ≤ k)).trans_eq ((Nat.mul_comm _ _).trans hk.symm)
  have he : (Nat.gcd r d₀ : ℝ) / r ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast hhalf
  constructor
  · rw [mul_div_assoc]
    linarith [frac p hgp, frac q hgq]
  · have hsm : (m:ℝ) / Nat.gcd p q ≤ 1/8 := by
      rw [div_le_div_iff₀ hgp0 (by norm_num), one_mul, mul_comm]
      exact_mod_cast hg
    rw [mul_div_assoc]
    linarith

public theorem appD_pairwise_sharp_proof (p : ℕ) (hp : 5 ≤ p) (hodd : Odd p) :
    (2 : ℝ) ^ p + 1 ^ (2 * p) = Real.sqrt (2 ^ p + 1) ^ 2 ∧ Nat.gcd p (2 * p) = p ∧
      ¬ IsSquare (2 ^ p + 1 : ℕ) := by
  refine ⟨by rw [Real.sq_sqrt (by positivity), one_pow], Nat.gcd_eq_left (dvd_mul_left _ _), ?_⟩
  have _ := hodd
  rintro ⟨x,hx⟩
  have hx4 : 4 ≤ x := by
    have h32 := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    by_contra! hn
    have hh := Nat.mul_le_mul (by omega : x ≤ 3) (by omega : x ≤ 3)
    omega
  have factor : (x - 1) * (x + 1) = 2 ^ p := by
    have hpos : 1 ≤ x * x := Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_mul, one_mul, mul_add, mul_one]
    omega
  have hdiv (y : ℕ) (hy : 2 < y) (hd : y ∣ 2 ^ p) : 4 ∣ y := by
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hk' : 2 ≤ k := by
      by_contra! h
      have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
      omega
    rw [hk]
    exact pow_dvd_pow 2 hk'
  have h1 := hdiv (x-1) (by omega) (by rw [← factor]; exact dvd_mul_right _ _)
  have h2 := hdiv (x+1) (by omega) (by rw [← factor]; exact dvd_mul_left _ _)
  omega

public theorem appD_catalan_slope_proof (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : (1 : ℚ) / p + 1 / q < 1) : (1 : ℚ) / p + 1 / q ≤ 5 / 6 := by
  have hp2 : 2 ≤ p := by
    by_contra! h'
    rw [show p = 1 by omega, Nat.cast_one, div_one] at h
    linarith [show (0:ℚ) ≤ 1/q by positivity]
  have hq2 : 2 ≤ q := by
    by_contra! h'
    rw [show q = 1 by omega, Nat.cast_one, div_one] at h
    linarith [show (0:ℚ) ≤ 1/p by positivity]
  have frac (u v : ℕ) (hu : 0 < u) (huv : u ≤ v) :
      1 / (v : ℚ) ≤ 1 / u := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast huv)
  rcases lt_or_eq_of_le hp2 with hp3|rfl
  · linarith [frac 3 p (by decide) hp3, frac 2 q (by decide) hq2]
  rcases lt_or_eq_of_le hq2 with hq3|rfl
  · norm_num at *
    have hh := frac 3 q (by decide) hq3
    norm_num at hh
    linarith
  · norm_num at h

public theorem appD_catalan_sharp_proof (p : ℕ) (hp : 3 ≤ p) :
    (2 ^ p - 1) % 8 = 7 ∧ ¬ IsSquare (2 ^ p - 1 : ℕ) ∧
      (2 : ℝ) ^ p - Real.sqrt (2 ^ p - 1) ^ 2 = 1 := by
  have h8 : 8 ∣ 2^p := pow_dvd_pow 2 hp
  have hp8 := Nat.le_of_dvd (pow_pos (by decide) p) h8
  refine ⟨by omega, ?_, ?_⟩
  · rintro ⟨x,hx⟩
    have hh : x*x % 4 = 3 := by omega
    rw [Nat.mul_mod] at hh
    have hx' : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx' with he|he|he|he <;> rw [he] at hh <;> contradiction
  · have h : (1:ℝ) ≤ 2^p := one_le_pow₀ (by norm_num)
    rw [Real.sq_sqrt (sub_nonneg.mpr h)]
    ring

end SzpiroFieldCosts
