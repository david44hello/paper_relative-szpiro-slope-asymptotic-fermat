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

/-! Discriminant-cost estimates for towers and the small Ree obstruction. -/

namespace SzpiroFieldCosts

public theorem sec3_sqrt_log_proof : ∃ K : ℝ, ∀ a e : ℝ, 2 ≤ e → e ≤ a →
    Real.sqrt e / Real.log e ≤ K * (Real.sqrt a / Real.log (2 * a)) := by
  refine ⟨6, ?_⟩
  intro a e he hea
  have he0 : 0 < e := by linarith
  have ha0 : 0 < a := by linarith
  have hl2 : Real.log 2 ≤ Real.log e := Real.log_le_log (by norm_num) he
  have hle : 1 / 2 ≤ Real.log e := by linarith [Real.log_two_gt_d9]
  have hla : 0 < Real.log (2*a) := Real.log_pos (by linarith)
  have hse := Real.sqrt_pos.mpr he0
  have hroot := Real.sqrt_le_sqrt hea
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos ha0 he0))
  rw [Real.log_sqrt (by positivity), Real.log_div ha0.ne' he0.ne',
    Real.sqrt_div ha0.le] at hs
  have haux : (Real.log a - Real.log e) / 2 ≤ Real.sqrt a / Real.sqrt e := by linarith
  rw [le_div_iff₀ hse] at haux
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hla, Real.log_mul (by norm_num) ha0.ne']
  linarith only [haux, mul_le_mul_of_nonneg_left hl2 hse.le,
    mul_le_mul_of_nonneg_right hroot (show 0 ≤ Real.log e by linarith),
    mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg a)]

public theorem sec3_sum_le_prod_pow_proof (c : ℝ) (hc : 0 < c) : ∃ K : ℝ, ∀ (s : Finset ℕ) (t : ℕ → ℝ),
    (∀ i ∈ s, 2 ≤ t i) → ∑ i ∈ s, t i ^ c ≤ K * (∏ i ∈ s, t i) ^ c := by
  let y := (2:ℝ)^c
  have hy : 1 < y := Real.one_lt_rpow (by norm_num) hc
  let K := y/(y-1)
  have hk : 0 < K := div_pos (by linarith) (by linarith)
  have hstep (x : ℝ) (hx : y ≤ x) : x ≤ K*(x-1) := by
    unfold K
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < y-1)]
    linarith
  refine ⟨K, ?_⟩
  intro s t ht
  suffices hu : ∑ i ∈ s, t i ^ c ≤ K * ((∏ i ∈ s, t i)^c-1) by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hi2 := ht i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, 2 ≤ t j := fun j hj => ht j (Finset.mem_insert_of_mem hj)
    have hp : 1 ≤ ∏ j ∈ s, t j := Finset.one_le_prod₀ (fun j hj => by linarith [hs j hj])
    have hp' := Real.one_le_rpow hp hc.le
    have ht' : y ≤ t i ^ c := Real.rpow_le_rpow (by norm_num) hi2 hc.le
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.mul_rpow (by linarith) (by linarith)]
    have hm := mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ K*(t i ^ c-1) from mul_nonneg hk.le (by linarith))
    linarith only [ih hs, hstep _ ht', hm]

public theorem thm3_3_ree_proof (β C : ℝ) (hβ : β < 3 / 7) (k₀ : ℕ) :
    ∃ k : ℕ, k₀ ≤ k ∧ C * (((3 : ℝ) ^ (2 * k + 1)) ^ 3 * (((3 : ℝ) ^ (2 * k + 1)) ^ 3 + 1) *
      ((3 : ℝ) ^ (2 * k + 1) - 1)) ^ β < ((3 : ℝ) ^ (2 * k + 1)) ^ 3 + 1 := by
  let γ := max β 0
  have hg : γ < 3/7 := max_lt hβ (by norm_num)
  have hg0 : 0 ≤ γ := le_max_right _ _
  have hgap : 0 < 3-7*γ := by linarith
  have hbase := Real.one_lt_rpow (by norm_num : (1:ℝ)<3) hgap
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hbase
  let k := max n k₀
  refine ⟨k, le_max_right _ _, ?_⟩
  let q := (3:ℝ)^(2*k+1)
  have hq : 3 ≤ q := by
    dsimp [q]
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ 2*k+1 by omega))
  have hq0 : 0 < q := by linarith
  have hq3 : q ≤ q^3 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ q by linarith) (by decide : 1 ≤ 3)
  let N := q^3*(q^3+1)*(q-1)
  have hN : 1 ≤ N := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)
  have hu : N ≤ q^7 := by
    have ht : (q^3+1)*(q-1) ≤ q^4 := by linarith
    unfold N
    rw [mul_assoc, show q^7 = q^3*q^4 by ring]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hcmp : N^β ≤ q^(7*γ) := by
    refine (Real.rpow_le_rpow_of_exponent_le hN (le_max_left β 0)).trans ?_
    rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast_mul hq0.le]
    exact Real.rpow_le_rpow (by linarith) hu hg0
  have hbig : C < q^(3-7*γ) := by
    unfold q
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    exact hn.trans_le (pow_le_pow_right₀ hbase.le (by omega))
  change C*N^β < q^3+1
  calc
    C*N^β < q^(3-7*γ)*N^β := mul_lt_mul_of_pos_right hbig (Real.rpow_pos_of_pos (by linarith) _)
    _ ≤ q^(3-7*γ)*q^(7*γ) := mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = q^3 := by rw [← Real.rpow_add hq0, sub_add_cancel]; norm_num
    _ < _ := by linarith

public theorem thm3_4_tower_proof (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C) : ∃ K : ℝ,
    ∀ (s : Finset ℕ) (n a b : ℕ → ℝ) (j : ℕ), j ∈ s →
      (∀ i ∈ s, 2 ≤ n i) → (∀ i ∈ s, 0 ≤ a i ∧ a i ≤ C * n i ^ (α / 2)) →
      (∀ i ∈ s, 1 ≤ b i ∧ b i ≤ C * n i ^ α) → (∀ i ∈ s, a i ^ 2 * b i ≤ C * n i ^ α) →
      (∀ i ∈ s, b i ≤ b j) →
      (∑ i ∈ s, a i) ^ 2 * b j ≤ K * (∏ i ∈ s, n i) ^ α := by
  have hhalf : 0 < α / 2 := by positivity
  obtain ⟨D,hD⟩ := sec3_sum_le_prod_pow_proof _ hhalf
  refine ⟨2*C + 2*C*(C*D)^2, ?_⟩
  intro s n a b j hj hn ha hb hc _
  let E := s.erase j
  have hs (i : ℕ) (hi : i ∈ E) : i ∈ s := (Finset.mem_erase.mp hi).2
  have hne : ∀ i ∈ E, 2 ≤ n i := fun i hi => hn i (hs i hi)
  have hn1 : 1 ≤ ∏ i ∈ E, n i := Finset.one_le_prod₀ (fun i hi => by linarith [hne i hi])
  have hn0 : 0 ≤ ∏ i ∈ E, n i := by linarith
  have hj0 : 0 < n j := by linarith [hn j hj]
  have hb0 : 0 ≤ b j := by linarith [(hb j hj).1]
  have hsum : (∑ i ∈ E, a i) ≤ C*D*(∏ i ∈ E, n i)^(α/2) := by
    calc
      _ ≤ ∑ i ∈ E, C * n i ^ (α / 2) := Finset.sum_le_sum (fun i hi => (ha i (hs i hi)).2)
      _ ≤ _ := by rw [← Finset.mul_sum, mul_assoc]; exact mul_le_mul_of_nonneg_left (hD E n hne) hC
  have hsq : (∑ i ∈ E, a i)^2 ≤ (C*D)^2 * (∏ i ∈ E, n i)^α := by
    have h' := pow_le_pow_left₀ (Finset.sum_nonneg (s := E) (f := a)
      (fun i hi => (ha i (hs i hi)).1)) hsum 2
    rw [mul_pow, ← Real.rpow_mul_natCast hn0, show α/2*((2:ℕ):ℝ) = α by push_cast; ring] at h'
    exact h'
  have hsplit : (∏ i ∈ s, n i)^α = (∏ i ∈ E, n i)^α * (n j)^α := by
    rw [← Finset.prod_erase_mul _ n hj, Real.mul_rpow hn0 hj0.le]
  rw [← Finset.sum_erase_add _ a hj, hsplit]
  have hmain := mul_le_mul_of_nonneg_right (Real.one_le_rpow hn1 hα.le)
    (show 0 ≤ C * n j ^ α by positivity)
  have herr := mul_le_mul hsq (hb j hj).2 hb0 (show 0 ≤ (C*D)^2 * (∏ i ∈ E, n i)^α by positivity)
  have hsqsum := mul_nonneg (sq_nonneg ((∑ i ∈ E, a i)-a j)) hb0
  change ((∑ i ∈ E, a i) + a j)^2 * b j ≤ _
  linarith only [hmain, herr, hsqsum, hc j hj]

end SzpiroFieldCosts
