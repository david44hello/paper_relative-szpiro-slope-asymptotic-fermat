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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field

/-! Ordered subsets, radical shares and bounds for special actions. -/

namespace SzpiroFieldCosts

public theorem thm3_2_choose_proof (m k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    ((m : ℝ) / k) ^ k ≤ (m.choose k : ℝ) ∧ 2 ^ k ≤ m.choose k := by
  have step (u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v) :
      ((v:ℝ)/u)^u ≤ (v.choose u : ℝ) := by
    induction u generalizing v with
    | zero => omega
    | succ u ih =>
      cases v with
      | zero => omega
      | succ v =>
        by_cases h0 : u = 0
        · simp [h0]
        have hu' : 0 < (u:ℝ) := by positivity
        have hv' : u ≤ v := by omega
        have hv'' : (u:ℝ) ≤ v := by exact_mod_cast hv'
        have hc := congrArg (Nat.cast (R := ℝ)) (Nat.add_one_mul_choose_eq v u)
        push_cast at hc
        have hratio : ((v:ℝ)+1)/(u+1) ≤ v/u := by
          rw [div_le_div_iff₀ (by positivity) hu']
          linarith
        rw [Nat.cast_succ, Nat.cast_succ, pow_succ']
        calc
          _ ≤ (((v:ℝ)+1)/(u+1)) * v.choose u :=
            mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (by positivity) hratio _).trans (ih v (by omega) hv')) (by positivity)
          _ = _ := by
            rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
            exact hc
  have h := step k m hk (by omega)
  have hm : (2:ℝ) ≤ (m:ℝ)/k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hkm
  exact ⟨h, by exact_mod_cast ((pow_le_pow_left₀ (by norm_num) hm k).trans h)⟩

public theorem thm3_2_ord_sub_deg_proof (b k m r : ℕ) (hb : 1 ≤ b) (hk : 1 ≤ k) (hkm : 2 * k ≤ m)
    (hmr : m ≤ r) :
    ((b : ℝ) - 1) * Real.log ((r : ℝ) + 1) + b * k * Real.log m ≤
      3 * Real.log (2 * (r : ℝ)) * Real.log (((m.choose k : ℕ) : ℝ) ^ b) := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hr : (m:ℝ) ≤ r := by exact_mod_cast hmr
  have hl : 0 ≤ Real.log (2*(r:ℝ)) := Real.log_nonneg (by linarith)
  have h₁ := Real.log_le_log (show 0 < (r:ℝ)+1 by positivity)
    (show (r:ℝ)+1 ≤ 2*(r:ℝ) by linarith)
  have h₂ := Real.log_le_log (show 0 < (m:ℝ) by linarith)
    (show (m:ℝ) ≤ 2*(r:ℝ) by linarith)
  have h₃ := Real.log_le_log (show 0 < (2:ℝ)^k by positivity)
    (show (2:ℝ)^k ≤ m.choose k by exact_mod_cast (thm3_2_choose_proof m k hk hkm).2)
  rw [Real.log_pow] at h₃
  have h₄ : 2*(k:ℝ) ≤ 3*Real.log (m.choose k) := by
    linarith [mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ Real.log 2 by
      linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)]
  rw [Real.log_pow]
  have hb₁ : (b:ℝ) - 1 ≤ b*(k:ℝ) := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_right hb₁ hl,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (b:ℝ)*k by positivity),
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (b:ℝ)*Real.log (2*r) by positivity)]

public theorem thm3_4_shares_proof {ι : Type*} (s : Finset ι) (H : ι → ℝ) (cB : ℝ) (hcB : 0 < cB)
    (hH : ∀ j ∈ s, 0 ≤ H j) :
    ∑ j ∈ s, leakageShare cB s H j ≤ 2 * cB ∧
      ∑ j ∈ s, H j / leakageShare cB s H j ≤ (∑ j ∈ s, Real.sqrt (H j)) ^ 2 / cB := by
  let A := ∑ i ∈ s, Real.sqrt (H i)
  constructor
  · have h1 : (s.card : ℝ) * (1 / (s.card : ℝ)) ≤ 1 := by
      by_cases he : (s.card : ℝ) = 0
      · simp [he]
      rw [← mul_div_assoc, mul_one, div_self he]
    have h2 : A / A ≤ 1 := by
      by_cases he : A = 0
      · simp [he]
      rw [div_self he]
    unfold leakageShare
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_div, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by change _ + A / A ≤ _; linarith) hcB.le
  · calc
      _ ≤ ∑ j ∈ s, Real.sqrt (H j) * A / cB := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hh := hH j hj
        by_cases hz : H j = 0
        · simp [hz]
        have hroot := Real.sqrt_pos.mpr (lt_of_le_of_ne hh (Ne.symm hz))
        have hA : 0 < A := lt_of_lt_of_le hroot
          (Finset.single_le_sum (f := fun i => Real.sqrt (H i)) (fun i _ => Real.sqrt_nonneg _) hj)
        have hl : cB * (Real.sqrt (H j)/A) ≤ leakageShare cB s H j :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hcB.le
        refine (div_le_div_of_nonneg_left hh (by positivity) hl).trans_eq ?_
        field_simp
        rw [Real.sq_sqrt hh]
      _ = _ := by rw [← Finset.sum_div, ← Finset.sum_mul, sq]

public theorem thm3_4_symmetric_proof (m n : ℝ) (hm : 2 ≤ m) :
    (m * (m - 1) / 2 ≤ n → Real.sqrt m ≤ Real.sqrt 2 * n ^ (1 / 4 : ℝ)) ∧
      ((m / 9) ^ 9 ≤ n → m ^ (3 / 2 : ℝ) ≤ 27 * n ^ (1 / 6 : ℝ) ∧
        m * Real.log (2 * m) ≤ 54 * n ^ (1 / 6 : ℝ)) := by
  have hm0 : 0 < m := by linarith
  have hp (x : ℝ) (hx : 0 ≤ x) : x^(3/2:ℝ) = x * Real.sqrt x := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num)
      (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
  constructor
  · intro h
    have hmn : (m/2)^2 ≤ n := by nlinarith
    have hn := Real.rpow_le_rpow (sq_nonneg _) hmn (show (0:ℝ) ≤ 1/4 by norm_num)
    rw [← Real.rpow_natCast_mul (by positivity), show ((2:ℕ):ℝ)*(1/4) = 1/2 by norm_num,
      ← Real.sqrt_eq_rpow] at hn
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul (by norm_num), show 2 * (m / 2) = m by ring]
  · intro h
    have hn := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/6 by norm_num)
    rw [← Real.rpow_natCast_mul (by positivity), show ((9:ℕ):ℝ)*(1/6) = 3/2 by norm_num,
      Real.div_rpow hm0.le (by norm_num), hp 9 (by norm_num), show Real.sqrt 9 = 3 by rw [show (9:ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]] at hn
    have hs : m ^ (3/2:ℝ) ≤ 27*n^(1/6:ℝ) := by linarith
    refine ⟨hs, ?_⟩
    have hlog : Real.log (2*m) ≤ 2 * Real.sqrt m := by
      rw [Real.log_mul (by norm_num) hm0.ne']
      have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm0)
      rw [Real.log_sqrt hm0.le] at hl
      linarith [Real.log_two_lt_d9]
    rw [hp m hm0.le] at hs
    linarith [mul_le_mul_of_nonneg_left hlog hm0.le]

end SzpiroFieldCosts
