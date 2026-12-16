-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! Jet weights, ruling projections and seven-term estimates. -/

namespace SzpiroFieldCosts

private theorem wall_step (n : ℕ) : cWall (n + 1) = n + cWall n := by
  unfold cWall
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]

private theorem wall_growth {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    cWall u + (v-u) ≤ cWall v := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [wall_step]; omega

private theorem wall_lower {l : ℕ} (hl : 2 ≤ l) : 1 ≤ (cWall l : ℝ) := by
  have hc : 1 ≤ cWall l := (show 1 ≤ cWall 2 by decide).trans (Nat.choose_le_choose 2 hl)
  exact_mod_cast hc

public theorem thm1_1_in_particular_proof (l : ℕ) (B A : ℝ) (h1 : 2 * (l : ℝ) - 3 ≤ B) (h2 : B ≤ A)
    (h3 : A ≤ (cWall l : ℝ)) :
    (l = 2 → A = 1) ∧ (l = 3 → A = 3) := by
  constructor <;> intro he <;> subst l <;>
    norm_num [cWall, Nat.choose_two_right] at * <;> linarith

public theorem thm1_2_n4_proof (B4 A41 A42 : ℝ) (hmax : A41 = max B4 A42) (hB : 2 * (4 : ℝ) - 3 ≤ B4)
    (hBc : B4 ≤ (cWall 4 : ℝ)) (hA42 : A42 ≤ (cWall 3 : ℝ)) :
    A41 = B4 ∧ 5 ≤ B4 ∧ B4 ≤ 6 := by
  norm_num [cWall, Nat.choose_two_right] at *
  rw [hmax, max_eq_left (by linarith : A42 ≤ B4)]
  exact ⟨rfl, hB, hBc⟩

public theorem thm1_2_n5_proof (B5 A51 A52 : ℝ) (hmax : A51 = max B5 A52) (hB : 2 * (5 : ℝ) - 3 ≤ B5)
    (hBc : B5 ≤ (cWall 5 : ℝ)) (hA52 : A52 ≤ (cWall 4 : ℝ)) :
    A51 = B5 ∧ 7 ≤ B5 ∧ B5 ≤ 10 := by
  norm_num [cWall, Nat.choose_two_right] at *
  rw [hmax, max_eq_left (by linarith : A52 ≤ B5)]
  exact ⟨rfl, hB, hBc⟩

public theorem sec2_1_weight_count_proof (n r p t j₁ : ℕ) (ht : t + r = n + 1) (ht1 : 1 ≤ t)
    (hrp : p + 1 ≤ r) (hj₁ : p ≤ j₁) (hj₁r : j₁ + 1 ≤ r) :
    min t j₁ + cWall (r - j₁ + 1) ≤ min t p + cWall (r - p + 1) ∧
      min t p + cWall (r - p + 1) ≤ cWall (n - p + 1) + 1 := by
  have h1 := wall_growth (u := r-j₁+1) (v := r-p+1) (by omega) (by omega)
  have h2 := wall_growth (u := r-p+1) (v := n-p+1) (by omega) (by omega)
  omega

public theorem sec2_1_riemann_hurwitz_proof (g lf nA nB degRf degR' : ℤ)
    (hRH : degRf = 2 * g - 2 + 2 * lf) (hsplit : degRf = degR' + (2 * lf - nA)) :
    degR' = 2 * g - 2 + nA ∧ degR' + nB - nA = 2 * g - 2 + nB := by
  omega

public theorem thm1_3_bounded_proof (c η l₀ χ d : ℝ) (hc : 0 ≤ c) (hη : 0 < η) (hl₀ : 0 ≤ l₀)
    (hup : d ≤ (c + η / 2) * (χ + 2 * l₀)) (hlow : (c + η) * χ ≤ d) :
    χ ≤ 2 * (2 * c + η) * l₀ / η ∧
      d ≤ (c + η / 2) * (2 * (2 * c + η) * l₀ / η + 2 * l₀) := by
  have _ := hl₀ -- The two-sided bound already suffices.
  have hx : χ ≤ 2*(2*c+η)*l₀/η := by
    rw [le_div_iff₀ hη]
    linarith
  exact ⟨hx, hup.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))⟩

public theorem thm2_Ul_two_forms_proof (l : ℕ) (b : ℝ)
    (hden : (cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b ≠ 0) :
    Ul l b = (cWall l : ℝ) - ((cWall l : ℝ) - 1) * ((cWall l : ℝ) - b) /
      ((cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b) := by
  rw [Ul, div_eq_iff hden]
  conv_rhs => rw [sub_mul, div_mul_cancel₀ _ hden]
  ring

public theorem thm2_U4_U5_proof (b : ℝ) :
    Ul 4 b = (35 * b - 6) / (5 * b + 4) ∧ Ul 5 b = (69 * b - 10) / (6 * b + 8) ∧
      Ul 5 7 = 473 / 50 := by
  norm_num [Ul, cWall, Nat.choose_two_right]
  constructor <;> congr 1 <;> ring

public theorem thm2_cancel_hQ_proof (l : ℕ) (b H S hQ e₁ e₂ : ℝ) (hl : 2 ≤ l) (hb : 1 ≤ b)
    (hK : H + ((cWall l : ℝ) - 1) * hQ ≤ (cWall l : ℝ) * S + e₂)
    (hσ : H ≤ b * S + (((l : ℝ) + 1) * b - 1) * hQ + e₁) :
    H ≤ Ul l b * S + (((cWall l : ℝ) - 1) * e₁ + (((l : ℝ) + 1) * b - 1) * e₂) /
      ((cWall l : ℝ) - 2 + ((l : ℝ) + 1) * b) := by
  have hc := wall_lower hl
  have hL : (2:ℝ) ≤ l := by exact_mod_cast hl
  have hB : 3 ≤ ((l:ℝ)+1)*b := by nlinarith
  have hd : 0 < (cWall l : ℝ) - 2 + ((l:ℝ)+1)*b := by linarith
  rw [Ul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hσ (sub_nonneg.mpr hc),
    mul_le_mul_of_nonneg_left hK (show 0 ≤ ((l:ℝ)+1)*b-1 by linarith)]

public theorem thm2_wall_proof (l : ℕ) (hl : 4 ≤ l) :
    (cWall (l - 1) : ℝ) + 2 < cWall l ∧ Ul l (cWall l) = cWall l ∧
      ∀ b : ℝ, 1 ≤ b → b < cWall l → Ul l b < cWall l := by
  have hh : cWall l = l-1 + cWall (l-1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ l)] using wall_step (l-1)
  have hw : (cWall (l-1):ℝ) + 2 < cWall l := by
    exact_mod_cast (by omega : cWall (l-1)+2 < cWall l)
  have hc : 2 < (cWall l : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (cWall (l-1))]
  have hd (b : ℝ) (hb : 1 ≤ b) : 0 < (cWall l:ℝ)-2+((l:ℝ)+1)*b :=
    add_pos (sub_pos.mpr hc) (by positivity)
  refine ⟨hw, ?_, ?_⟩
  · rw [thm2_Ul_two_forms_proof _ _ (hd _ (by linarith)).ne', sub_self, mul_zero, zero_div, sub_zero]
  · intro b hb hbc
    rw [thm2_Ul_two_forms_proof _ _ (hd _ hb).ne']
    exact sub_lt_self _ (div_pos (mul_pos (by linarith) (by linarith)) (hd _ hb))

public theorem thm2_iff_proof (l : ℕ) (hl : 4 ≤ l) (B A : ℝ) (hB1 : 2 * (l : ℝ) - 3 ≤ B)
    (hBc : B ≤ cWall l) (hBA : B ≤ A) (hA : A ≤ max ((cWall (l - 1) : ℝ) + 2) (Ul l B)) :
    A = cWall l ↔ B = cWall l := by
  obtain ⟨hw,he,hs⟩ := thm2_wall_proof l hl
  have hL : (4:ℝ) ≤ l := by exact_mod_cast hl
  constructor
  · intro ha
    by_contra hn
    have hu := hs B (by linarith) (lt_of_le_of_ne hBc hn)
    exact (max_lt hw hu).not_ge (ha ▸ hA)
  · intro hbc
    rw [hbc, he, max_eq_right hw.le] at hA
    exact le_antisymm hA (hbc ▸ hBA)

public theorem appA_sevenK_proof (H S hQ hJ : ℝ) (hK : H + 9 * hQ + hJ ≤ 10 * S) (hS : S < H / 9)
    (hJ0 : 0 ≤ hJ) :
    9 * hQ + hJ < H / 9 ∧ hQ < H / 81 := by
  constructor <;> linarith

public theorem appA_case2_pairs_proof :
    (cWall (7 - 3), (cWall (7 - 3) + 1) * (3 - 1)) = (6, 14) ∧
      (cWall (7 - 4), (cWall (7 - 4) + 1) * (4 - 1)) = (3, 12) ∧
      (cWall (7 - 5), (cWall (7 - 5) + 1) * (5 - 1)) = (1, 8) ∧
      (cWall (7 - 6), (cWall (7 - 6) + 1) * (6 - 1)) = (0, 5) := by
  decide

public theorem appA_case2_contra_proof (k₀ : ℕ) (hk₀ : 3 ≤ k₀) (hk₀' : k₀ ≤ 6) (H S hQ : ℝ) (hH : 0 < H)
    (hS : S < H / 9) (hQb : hQ ≤ H / 81)
    (hbound : H ≤ (cWall (7 - k₀) : ℝ) * S +
      ((cWall (7 - k₀) : ℝ) + 1) * ((k₀ : ℝ) - 1) * hQ) :
    False := by
  interval_cases k₀ <;> norm_num [cWall, Nat.choose_two_right] at hbound <;> linarith

public theorem appA_case3_proof (H hQ hE₀ hJ : ℝ) (hH : 0 < H) (hQ0 : 0 ≤ hQ) (hJE : 4 * hE₀ ≤ hJ)
    (hbound : H ≤ 6 * (hQ + hE₀)) (hcounter : 9 * hQ + hJ < H / 9) : False := by
  linarith

public theorem appA_wronskian_proof (d L r χ : ℝ) :
    (∑ i ∈ Finset.range 5, i) = 10 ∧ cWall 6 = 15 ∧
      (2 * (d - L) + 10 * r ≤ 15 * χ → d ≤ 15 / 2 * χ + L - 5 * r) := by
  exact ⟨by decide, by decide, by intro h; linarith⟩

public theorem appA_six_split_proof (L T t : ℝ) (ht : 0 ≤ t) :
    L * T + t ≤ 3 / 2 * max (L * T - t) (4 * t) := by
  have _ := ht -- The maximum estimate works with either sign of t.
  rcases le_total (L*T-t) (4*t) with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

public theorem appA_six_combination_proof (H S d χ L r T t e M : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hM : M = max (L * T - t) (4 * t)) (hS : χ * T + M - e ≤ S)
    (hd : d ≤ 15 / 2 * χ + L - 5 * r) (hH : H ≤ d * T + t) (he1 : e ≤ L * T + t)
    (he2 : e ≤ r * T) :
    H - 15 / 2 * S ≤ -(9 / 4) * M ∧ H ≤ 15 / 2 * S := by
  have _ := hr -- The loss term is paid for by he2 even without this sign.
  have hsplit := appA_six_split_proof L T t ht
  rw [← hM] at hsplit
  have hM0 : 0 ≤ M := by rw [hM]; exact le_max_of_le_right (by positivity)
  have hsave : H - 15/2*S ≤ -(9/4)*M := by
    linarith [mul_le_mul_of_nonneg_right hd hT]
  exact ⟨hsave, by linarith⟩

public theorem thm2_3_B6_proof (B5 B6 : ℝ) (hB6 : 2 * (6 : ℝ) - 3 ≤ B6) (h56 : B5 ≤ B6) :
    max B5 (15 / 2) ≤ B6 ∧ 1 / B6 ≤ 1 / 9 := by
  have h9 : 9 ≤ B6 := by linarith
  exact ⟨max_le h56 (by linarith), one_div_le_one_div_of_le (by norm_num) h9⟩

public theorem sec2_2_local_loss_proof {ι : Type*} [Fintype ι] [Nonempty ι] (hcard : 2 ≤ Fintype.card ι)
    (m u : ι → ℕ)
    (hcase : (∃ j, m j = 0) ∨ (∀ j, Finset.univ.inf' Finset.univ_nonempty m ≤ u j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun j => m j + u j) ≤ ∑ j, u j := by
  classical
  have hsum (i : ι) := Finset.single_le_sum (s := Finset.univ)
    (f := u) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rcases hcase with ⟨i, hi⟩ | h
  · refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
    simpa [hi] using hsum i
  · have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty m
    obtain ⟨j,hji⟩ := exists_ne i
    have hj := Finset.single_le_sum (s := Finset.univ.erase i) (f := u)
      (fun j _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hm := h j
    rw [he] at hm
    refine (Finset.inf'_le _ hi).trans ?_
    rw [← Finset.sum_erase_add _ u hi]
    exact Nat.add_le_add_right (hm.trans hj) _

public theorem sec2_2_local_gain_proof {ι : Type*} [Fintype ι] [Nonempty ι] (m u : ι → ℕ)
    (hm : ∀ j, m j = 0) (hu : ∃ j j', u j ≠ u j') :
    Finset.univ.inf' Finset.univ_nonempty (fun j => m j + u j) + 1 ≤ ∑ j, u j := by
  obtain ⟨i,j,hne⟩ := hu
  have bound (k : ι) : Finset.univ.inf' Finset.univ_nonempty (fun j => m j + u j) ≤ u k := by
    simpa only [hm, zero_add] using Finset.inf'_le (fun j => m j + u j) (Finset.mem_univ k)
  have hsum (k : ι) : u k ≤ ∑ j, u j :=
    Finset.single_le_sum (f := u) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
  have hi := bound i
  have hj := bound j
  have hsi := hsum i
  have hsj := hsum j
  omega

end SzpiroFieldCosts
