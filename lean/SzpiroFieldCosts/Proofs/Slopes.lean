-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Endpoint obstructions, discriminant elimination and limiting coefficients. -/

namespace SzpiroFieldCosts

public theorem thm5_3_walls_proof (hj Q C Δ : ℕ → ℝ) (K₀ A B K : ℝ) (hQ : ∀ n, hj n ≤ Q n + K₀)
    (hC0 : ∀ n, 0 ≤ C n) (hΔ0 : ∀ n, 0 ≤ Δ n) :
    ((∃ M : ℝ, ∀ n, C n ≤ M) →
        Filter.Tendsto (fun n => hj n - 6 * Δ n) Filter.atTop Filter.atTop →
        B ≤ 6 → ¬ ∀ n, Q n ≤ A * C n + B * Δ n + K) ∧
      ((∃ M : ℝ, ∀ n, C n ≤ M) →
        Filter.Tendsto (fun n => hj n - 3 * Δ n) Filter.atTop Filter.atTop →
        B ≤ 3 → ¬ ∀ n, Q n ≤ A * C n + B * Δ n + K) ∧
      ((∃ M : ℝ, ∀ n, Δ n ≤ M) →
        Filter.Tendsto (fun n => hj n - 6 * C n) Filter.atTop Filter.atTop →
        A ≤ 6 → ¬ ∀ n, Q n ≤ A * C n + B * Δ n + K) := by
  have cap (u M a : ℝ) (hu : 0 ≤ u) (hM : u ≤ M) : a*u ≤ max a 0 * M :=
    (mul_le_mul_of_nonneg_right (le_max_left a 0) hu).trans
      (mul_le_mul_of_nonneg_left hM (le_max_right a 0))
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨M,hM⟩ ht hb ha
    obtain ⟨n,hn⟩ := (ht.eventually (Filter.eventually_gt_atTop (max A 0 * M + K + K₀))).exists
    linarith [cap _ _ A (hC0 n) (hM n), hQ n, ha n, mul_le_mul_of_nonneg_right hb (hΔ0 n)]
  · rintro ⟨M,hM⟩ ht hb ha
    obtain ⟨n,hn⟩ := (ht.eventually (Filter.eventually_gt_atTop (max A 0 * M + K + K₀))).exists
    linarith [cap _ _ A (hC0 n) (hM n), hQ n, ha n, mul_le_mul_of_nonneg_right hb (hΔ0 n)]
  · rintro ⟨M,hM⟩ ht ha hb
    obtain ⟨n,hn⟩ := (ht.eventually (Filter.eventually_gt_atTop (max B 0 * M + K + K₀))).exists
    linarith [cap _ _ B (hΔ0 n) (hM n), hQ n, hb n, mul_le_mul_of_nonneg_right ha (hC0 n)]

public theorem thm6_2_delta_free_proof (n h K Z hc B ΔL : ℝ) (hK : 1 ≤ K) (hZ : 1 ≤ Z) (hc0 : 0 ≤ hc)
    (hB : 1 ≤ B) (hh : 0 < h) (hn : n * h ≤ K * (Z + hc + ΔL))
    (hΔ : ΔL ≤ K * (1 + h + hc)) (hlow : 1 ≤ K * B * h) :
    n ≤ 3 * K ^ 3 * B * (Z + hc) := by
  have hK0 : 0 ≤ K := by linarith
  have hbase : 1 ≤ Z + hc := by linarith
  have hkb : 1 ≤ K * B * (Z + hc) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK hB) hbase
  apply (mul_le_mul_iff_left₀ hh).mp
  calc
    n*h ≤ K * (Z + hc + ΔL) := hn
    _ ≤ K * (2 * K * (Z + hc) + K*h) := by
      apply mul_le_mul_of_nonneg_left _ hK0
      linarith [mul_le_mul_of_nonneg_left hZ hK0,
        mul_le_mul_of_nonneg_right hK (show 0 ≤ Z+hc by linarith)]
    _ ≤ 3*K^3*B*(Z+hc)*h := by
      linarith only [mul_le_mul_of_nonneg_left hlow (show 0 ≤ K^2*(Z+hc) by positivity),
        mul_le_mul_of_nonneg_left hkb (show 0 ≤ K^2*h by positivity)]

public theorem thm7_1_limit_proof (d w : ℝ) (hd : 2 ≤ d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c η : ℝ, 0 < c ∧ c < ε ∧ 0 < η ∧ η < ε ∧
      (d * (1 - c) - 1 - η) * d ≤ (w + c + η) * (d - 1)) : d ≤ w := by
  by_contra! hwd
  let D := (d-w)*(d-1)
  let M := d^2 + 3*d - 2
  have hD : 0 < D := mul_pos (sub_pos.mpr hwd) (by linarith)
  have hM : 0 < M := by unfold M; nlinarith
  obtain ⟨c,η,_,hc,_,hη,hb⟩ := h (D/M) (div_pos hD hM)
  have hc' := mul_lt_mul_of_pos_right hc (show 0 < d^2+d-1 by nlinarith)
  have hη' := mul_lt_mul_of_pos_right hη (show 0 < 2*d-1 by linarith)
  have he : D/M*M = D := div_mul_cancel₀ _ hM.ne'
  unfold D M at hc' hη' he
  linarith only [hc', hη', he, hb]

public theorem appE_sharp_proof (d b w β : ℝ) (hb : 1 ≤ b) (hβ : β ≤ 0)
    (h : ∀ ε : ℝ, 0 < ε → ∃ ρ η : ℝ, 0 < ρ ∧ ρ < ε ∧ 0 < η ∧ η < ε ∧
      (d - 1 - η) * b ≤ (d - 2) * b + (w + η) * b + 2 * β * (b - ρ)) :
    (d - 2) + d + 2 * ((1 - d) / 2) = d - 1 ∧ d - 1 ≤ (d - 2) + w + 2 * β ∧
      ∀ δ : ℝ, 0 < δ → ¬ (d - 1 ≤ (d - 2) + (d - δ) + 2 * ((1 - d) / 2)) ∧
        ¬ (d - 1 ≤ (d - 2) + d + 2 * ((1 - d) / 2 - δ)) := by
  have hb0 : 0 < b := by linarith
  have hlim : d - 1 ≤ (d - 2) + w + 2 * β := by
    by_contra! hwd
    let D := (d-1-((d-2)+w+2*β))*b
    let M := 2*b - 2*β
    have hD : 0 < D := mul_pos (sub_pos.mpr hwd) hb0
    have hM : 0 < M := by unfold M; linarith
    obtain ⟨ρ,η,_,hρ,_,hη,hbnd⟩ := h (D/M) (div_pos hD hM)
    have hρ' := mul_le_mul_of_nonneg_right hρ.le (show 0 ≤ -2*β by linarith)
    have hη' := mul_lt_mul_of_pos_right hη (show 0 < 2*b by positivity)
    have he : D/M*M = D := div_mul_cancel₀ _ hM.ne'
    unfold D M at hρ' hη' he
    linarith only [hρ', hη', he, hbnd]
  refine ⟨by ring, hlim, ?_⟩
  intro δ hδ
  constructor <;> linarith

end SzpiroFieldCosts
