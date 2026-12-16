-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Permutation exponents, tower lower bounds, and independent slot estimates. -/

namespace SzpiroFieldCosts

public theorem tab2_classical_proof :
    (∀ n : ℕ, 2 ≤ n → ((n : ℚ) - 1) / ((n : ℚ) ^ 2 - 1) ≤ 1 / 3) ∧
      (∀ n : ℕ, 3 ≤ n → (2 * (n : ℚ) - 3) / ((n : ℚ) ^ 2 - 1) ≤ 3 / 8) ∧
      (∀ l : ℕ, 2 ≤ l → (2 * (l : ℚ) - 1) / (2 * (l : ℚ) ^ 2 + l) ≤ 3 / 10) ∧
      (∀ l : ℕ, 4 ≤ l → (2 * (l : ℚ) - 2) / (2 * (l : ℚ) ^ 2 - l) ≤ 3 / 14) ∧
      ((2 : ℚ) - 1) / (2 ^ 2 - 1) = 1 / 3 ∧ (2 * (3 : ℚ) - 3) / (3 ^ 2 - 1) = 3 / 8 ∧
      (2 * (2 : ℚ) - 1) / (2 * 2 ^ 2 + 2) = 3 / 10 ∧
      (2 * (4 : ℚ) - 2) / (2 * 4 ^ 2 - 4) = 3 / 14 ∧
      (1 : ℚ) / 3 ≤ 3 / 8 ∧ (3 : ℚ) / 10 ≤ 3 / 8 ∧ (3 : ℚ) / 14 ≤ 3 / 8 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro n hn
    have he : (2:ℚ) ≤ n := by exact_mod_cast hn
    apply (div_le_div_iff₀ (by nlinarith) (by norm_num)).mpr
    nlinarith
  · intro n hn
    have he : (3:ℚ) ≤ n := by exact_mod_cast hn
    apply (div_le_div_iff₀ (by nlinarith) (by norm_num)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 3*(n:ℚ)-7 by linarith)]
  · intro l hl
    have he : (2:ℚ) ≤ l := by exact_mod_cast hl
    apply (div_le_div_iff₀ (by nlinarith) (by norm_num)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 6*(l:ℚ)-5 by linarith)]
  · intro l hl
    have he : (4:ℚ) ≤ l := by exact_mod_cast hl
    apply (div_le_div_iff₀ (by nlinarith) (by norm_num)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 6*(l:ℚ)-7 by linarith)]

public theorem tab2_exceptional_proof :
    max ((5 : ℚ) / 14) (max (15 / 52) (9 / 28)) = 5 / 14 ∧
      max ((16 : ℚ) / 78) (max (21 / 78) (max (27 / 133) (57 / 248))) = 7 / 26 ∧
      max ((2 : ℚ) / 5) (max (3 / 7) (10 / 26)) = 3 / 7 ∧ (10 : ℚ) / 26 = 5 / 13 ∧
      (5 : ℚ) / 14 ≤ 3 / 8 ∧ (7 : ℚ) / 26 ≤ 3 / 8 ∧
      (3 : ℚ) / 8 < 5 / 13 ∧ (5 : ℚ) / 13 < 2 / 5 ∧ (2 : ℚ) / 5 < 3 / 7 := by
  norm_num [max_def]

public theorem sec3_legendre_proof (l N : ℕ) (hl : l.Prime) :
    l ^ padicValNat l N.factorial ≤ l ^ N := by
  have : Fact l.Prime := ⟨hl⟩
  exact Nat.pow_le_pow_right hl.pos (padicValNat_factorial_le l N)

public theorem sec3_no_alt_section_proof (N : ℕ) :
    2 * N < (6 * N + 6) / 3 ∧ 2 * N < (6 * N + 6) / 2 - 1 := by
  omega

public theorem thm3_3_S_sq_proof (a r S : ℝ) (ha : 1 ≤ a) (hr : r ≤ max 5 a) (hS : Real.sqrt a ≤ S) :
    5 < r → r ≤ S ^ 2 := by
  have _ := ha
  intro hr5
  have hra : r ≤ a := by rcases le_max_iff.mp hr with h|h <;> linarith
  exact hra.trans ((Real.sq_sqrt (by linarith : 0 ≤ a)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hS 2))

public theorem thm3_3_lower_proof (u uM S E EM r : ℝ) (hu : 1 ≤ u) (huM : u ≤ uM) (hE : 0 ≤ E)
    (hEM : E ≤ EM) (hS : 0 ≤ S) (hr0 : 0 ≤ r) (hSr : 5 < r → r ≤ S ^ 2) :
    (u ^ 2 + r) * E ≤ 6 * ((uM + S) ^ 2 * EM) := by
  have _ := hr0
  have hUs : 1 ≤ uM + S := by linarith
  have hu2 := pow_le_pow_left₀ (by linarith : 0 ≤ u) (by linarith : u ≤ uM+S) 2
  have hr : r ≤ 5 * (uM+S)^2 := by
    rcases le_or_gt r 5 with h|h
    · nlinarith
    · nlinarith [hSr h, mul_nonneg (show 0 ≤ uM by linarith) hS]
  have h : u^2 + r ≤ 6*(uM+S)^2 := by linarith
  rw [← mul_assoc]
  exact mul_le_mul h hEM hE (by positivity)

public theorem thm3_4_dickson_2520_proof :
    Fintype.card (alternatingGroup (Fin 7)) = 2520 ∧
      (∀ q : ℕ, q ^ 3 - q ≠ 2520 ∧ q ^ 3 - q ≠ 2 * 2520) ∧
      8 ^ 3 - 8 < 2520 ∧ 2520 < 16 ^ 3 - 16 ∧
      (17 ^ 3 - 17) / 2 < 2520 ∧ 2520 < (19 ^ 3 - 19) / 2 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [card_alternatingGroup, Fintype.card_fin]
    decide
  · intro q
    have bounds (a : ℕ) (h : a^3 - a = 2520 ∨ a^3 - a = 5040) : a ≤ 17 := by
      by_contra! h18
      have hlarge := Nat.mul_le_mul_right a (Nat.pow_le_pow_left (by omega : 18 ≤ a) 2)
      rw [← pow_succ] at hlarge
      change 324 * a ≤ a^3 at hlarge
      omega
    by_cases hu : q ≤ 17
    · interval_cases q <;> decide
    · constructor <;> intro h <;> apply hu <;> apply bounds <;> omega

public theorem thm3_2_moments_proof (z k m EX EX2 : ℝ) (hz : 0 < z) (hk : 0 < k) (hm : 1 < m)
    (h1 : EX = z * k / m) (h2 : EX2 = z * (z - 1) * k * (k - 1) / (m * (m - 1)) + z * k / m) :
    EX2 / EX = 1 + (z - 1) * (k - 1) / (m - 1) := by
  have hx := sub_pos.mpr hm
  rw [h1, h2]
  field_simp
  ring

public theorem thm3_2_half_proof (m k : ℕ) (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    (1 : ℝ) / 2 ≤ ((m : ℝ) - k) / ((m : ℝ) - 1) := by
  have hm : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm' : 2*(k:ℝ) ≤ m := by exact_mod_cast hkm
  rw [le_div_iff₀ (by linarith : 0 < (m:ℝ)-1)]
  linarith

public theorem thm3_2_concave_proof {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    (1 - ∏ i ∈ s, (1 - a i)) / 2 ≤ 1 - ∏ i ∈ s, (1 - a i / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi' := ha i (Finset.mem_insert_self _ _)
    have hs := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hp : ∏ j ∈ s, (1-a j) ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj => sub_nonneg.mpr (hs j hj).2)
        (fun j hj => by linarith [(hs j hj).1])
    have hscale := mul_le_mul_of_nonneg_left (ih hs) (show 0 ≤ 1-a i/2 by linarith)
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    linarith [mul_le_mul_of_nonneg_left hp hi'.1]

public theorem thm3_2_assembly_proof (s : ℕ) (δ Δ : ℕ → ℝ) (δM δF : ℝ) (h0 : δ 0 = 0) (hF : δ s = δF)
    (hΔ : ∀ i, Δ i = δ (i + 1) - δ i) (hM : δM ≤ δF + 2 * ∑ i ∈ Finset.range s, Δ i) :
    δM ≤ 3 * δF := by
  simp_rw [hΔ] at hM
  rw [Finset.sum_range_sub, h0, hF] at hM
  linarith

end SzpiroFieldCosts
