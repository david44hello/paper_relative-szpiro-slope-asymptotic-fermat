-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-! Taylor and cyclotomic bounds and the quadratic test family. -/

namespace SzpiroFieldCosts

public theorem thm4_1_taylor_proof (ℓ ρ k₀ h h₀ LT : ℝ) (hℓ : 2 ≤ ℓ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hk : 0 < k₀) (hh : 0 ≤ h) (hLT : 2 / 3 * (ℓ - 1) * k₀ ≤ LT)
    (hmin : -(ℓ + ρ) * h₀ + LT * h ≤ 0) :
    h ≤ 9 / 2 * h₀ / k₀ := by
  have hx : 0 < ℓ - 1 := by linarith
  have hu : 0 ≤ LT := (show 0 ≤ 2/3*(ℓ-1)*k₀ by positivity).trans hLT
  have hh₀ : 0 ≤ h₀ := by
    by_contra! hv
    have hneg := mul_neg_of_pos_of_neg (show 0 < ℓ+ρ by linarith) hv
    linarith [mul_nonneg hu hh]
  apply (le_div_iff₀ hk).mpr
  apply (mul_le_mul_iff_right₀ hx).mp
  linarith [mul_le_mul_of_nonneg_right hLT hh,
    mul_le_mul_of_nonneg_right (show ℓ+ρ ≤ 3*(ℓ-1) by linarith) hh₀]

public theorem thm4_1_quadratic_proof (D δF C h h₀ k₀ : ℝ) (hD : 2 ≤ D) (hk : 0 < k₀)
    (hδ : δF ≤ (D - 1) * (Real.log (2 * C) + 2 * h)) (hh : h ≤ 9 / 2 * h₀ / k₀) :
    k₀ / 9 * (δF / (D - 1) - Real.log (2 * C)) ≤ h₀ := by
  have hp : 0 < D-1 := by linarith
  have hv : δF / (D-1) ≤ Real.log (2*C) + 2*h := by
    rwa [div_le_iff₀ hp, mul_comm _ (D-1)]
  rw [le_div_iff₀ hk] at hh
  linarith [mul_le_mul_of_nonneg_left hv hk.le]

public theorem thm4_2_log_house_proof (J w f Y₁' : ℝ) (hJ : 0 < J) (hf : 0 < f)
    (h : Real.sqrt f / (16 * 2 ^ w) ≤ J * 2 ^ w * Real.exp (2 * Y₁')) :
    Real.log f / 4 - w * Real.log 2 - (Real.log 16 + Real.log J) / 2 ≤ Y₁' := by
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hf.le,
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul hJ.ne' (by positivity), Real.log_rpow (by norm_num)] at hlog
  linarith

public theorem thm4_2_exp390_proof (H X Y₁ Q b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hY : Y₁ ≤ Real.exp (-(390 * X)) * H) (hQ : Q ≤ b * c * Y₁) :
    Real.exp (390 * X) / (b * c) * Q ≤ H := by
  have h1 := mul_le_mul_of_nonneg_left hQ (div_pos (Real.exp_pos (390*X)) (mul_pos hb hc)).le
  refine h1.trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (mul_pos hb hc).ne']
  rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)] at hY
  exact hY

public theorem thm4_3_family_proof {R : Type*} [CommRing R] (P x : R)
    (hx : x ^ 2 - (P ^ 2 + 2) * x + 1 = 0) :
    (P ^ 2 + 2) ^ 2 - 4 = P ^ 2 * (P ^ 2 + 4) ∧ (x - 1) ^ 2 = P ^ 2 * x := by
  constructor
  · ring
  · linear_combination hx

public theorem thm4_3_lower_proof (m₀ ξ B C K : ℝ) (hm : 4 < m₀) (hξ : 0 ≤ ξ) (hC : 0 ≤ C)
    (hpos : 0 < 1 - 4 / m₀ - C * ξ)
    (hseq : ∀ L : ℝ, ∃ hK hA δ h : ℝ, L ≤ h ∧ (1 - 4 / m₀) * h - K ≤ hK ∧ hA ≤ C * h + K ∧
      0 ≤ δ ∧ δ ≤ h + K ∧ hK ≤ ξ * hA + B * δ + K) :
    1 - 4 / m₀ - C * ξ ≤ B := by
  have _ := hm
  have _ := hC
  by_contra! h
  let D := 1 - 4 / m₀ - C*ξ - max B 0
  have hD : 0 < D := sub_pos.mpr (max_lt h hpos)
  obtain ⟨hK,hA,δ,u,hl,hk,ha,hzero,hd,hb⟩ := hseq ((2*K + ξ*K + max B 0*K + 1) / D)
  rw [div_le_iff₀ hD] at hl
  have hbd : B*δ ≤ max B 0*(u+K) :=
    (mul_le_mul_of_nonneg_right (le_max_left B 0) hzero).trans
      (mul_le_mul_of_nonneg_left hd (le_max_right B 0))
  dsimp only [D] at hl
  linarith only [hl, hk, hb, hbd, mul_le_mul_of_nonneg_left ha hξ]

end SzpiroFieldCosts
