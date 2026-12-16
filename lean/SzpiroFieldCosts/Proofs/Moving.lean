-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SzpiroFieldCosts.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Primorial

/-! Monic expansions, moving evaluations, and the factorial estimates. -/

namespace SzpiroFieldCosts

open Polynomial

/-- Iterated monic division. Each division contributes the next coefficient,
and every quotient retains its leading term. -/
private theorem monic_digits (d : ℕ) (hd : 2 ≤ d) (x : ℤ[X]) (hx : x.Monic)
    (hdeg : x.natDegree = d) (n : ℕ) (p : ℤ[X]) (hp : p.Monic)
    (hpd : p.natDegree = d*n + (d-1)) :
    ∃ f : Fin (n + 1) → ℤ[X], (∀ j, (f j).natDegree ≤ d - 1) ∧
      p = ∑ j : Fin (n + 1), f j * x ^ (j : ℕ) ∧
      (f (Fin.last n)).Monic ∧ (f (Fin.last n)).natDegree = d - 1 := by
  induction n generalizing p with
  | zero =>
    simp only [mul_zero, zero_add] at hpd
    exact ⟨fun _ => p, fun _ => hpd.le, by simp, hp, hpd⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hpd
    have hx1 : x ≠ 1 := by intro h; rw [h, natDegree_one] at hdeg; omega
    have hle : x.degree ≤ p.degree := by
      rw [degree_eq_natDegree hx.ne_zero, degree_eq_natDegree hp.ne_zero, Nat.cast_le]
      omega
    have hquo : (p /ₘ x).Monic :=
      (leadingCoeff_divByMonic_of_monic hx hle).trans hp.leadingCoeff
    obtain ⟨f,hf,he,hm,hfd⟩ := ih (p /ₘ x) hquo (by rw [natDegree_divByMonic _ hx]; omega)
    let g : Fin (n + 2) → ℤ[X] := Fin.cons (p %ₘ x) f
    refine ⟨g, ?_, ?_, by simpa [g, Fin.cons_last] using hm,
      by simpa [g, Fin.cons_last] using hfd⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have hr := natDegree_modByMonic_lt p hx hx1
        simp only [g, Fin.cons_zero]
        omega
      · simpa [g] using hf j
    · rw [Fin.sum_univ_succ]
      simp only [g, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one,
        Fin.cons_succ, Fin.val_succ, pow_succ, ← mul_assoc, ← Finset.sum_mul, ← he]
      rw [mul_comm (p /ₘ x), modByMonic_add_div]

public theorem thm7_1_T5_proof {R : Type*} [CommRing R] (T : R) :
    T ^ 5 = (T + 2) * (T ^ 2 - T) ^ 2 + (3 * T + 1) * (T ^ 2 - T) + T := by
  ring

public theorem thm7_1_monic_expand_proof (d : ℕ) (hd : 2 ≤ d) (x : ℤ[X]) (hx : x.Monic)
    (hdeg : x.natDegree = d) :
    ∃ f : Fin (d + 1) → ℤ[X], (∀ j, (f j).natDegree ≤ d - 1) ∧
      (X : ℤ[X]) ^ (d * (d + 1) - 1) = ∑ j : Fin (d + 1), f j * x ^ (j : ℕ) ∧
      (f (Fin.last d)).Monic ∧ (f (Fin.last d)).natDegree = d - 1 := by
  apply monic_digits d hd x hx hdeg d _ (monic_X_pow _)
  rw [natDegree_X_pow, Nat.mul_succ]
  omega

public theorem thm7_1_counts_proof (d j : ℕ) (hd : 2 ≤ d) :
    d * (d - 1) + (d - 1) = d ^ 2 - 1 ∧ d ^ 2 - 1 < d * (d + 1) - 1 ∧
      ((d : ℤ) * (d + 1) - 1 - d * j) ≡ 1 - j [ZMOD ((d : ℤ) - 1)] ∧
      (2 ≤ j → j ≤ d - 1 →
        (d : ℤ) * (d + 1) - 1 - d * j - (d - j) = ((d : ℤ) - 1) * (d + 1 - j) ∧
          0 ≤ ((d : ℤ) - 1) * (d + 1 - j)) := by
  have he : d * (d-1) + d = d ^ 2 := by
    calc
      _ = d * (d-1+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega), sq]
  rw [Nat.mul_succ, ← sq d]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨(j:ℤ) - d - 2, by ring⟩
  · intro _ hj
    exact ⟨by ring, mul_nonneg (by omega) (by omega)⟩

public theorem thm7_3_chebyshev_proof (N : ℕ) :
    ∑ p ∈ Finset.filter Nat.Prime (Finset.range (N + 1)), Real.log p ≤ N * Real.log 4 := by
  have hp : (primorial N : ℝ) ≤ 4 ^ N := by exact_mod_cast primorial_le_four_pow N
  have h := Real.log_le_log (by exact_mod_cast primorial_pos N) hp
  rw [Real.log_pow, primorial, Nat.cast_prod,
    Real.log_prod (fun p hp => by exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne')] at h
  exact h

public theorem thm7_3_o_factorial_proof (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ≤ ε * Real.log (N.factorial) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (2 / ε))
  have hm0 := (Real.exp_pos _).trans hm
  have hm' : 2 ≤ ε * Real.log m := by
    rw [mul_comm, ← div_le_iff₀ hε]
    exact (Real.exp_le_exp.mp (by rw [Real.exp_log hm0]; exact hm.le : Real.exp (2/ε) ≤ Real.exp (Real.log m)))
  refine ⟨2*m, ?_⟩
  intro N hn
  have hmp : 0 < m := by exact_mod_cast hm0
  have hbound : m^(N-m) ≤ N.factorial :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
      (Nat.factorial_mul_pow_sub_le_factorial (by omega))
  have hb := Real.log_le_log (pow_pos hm0 (N-m)) (show (m:ℝ)^(N-m) ≤ N.factorial by exact_mod_cast hbound)
  rw [Real.log_pow] at hb
  have hs : (N:ℝ) ≤ 2 * ((N-m:ℕ):ℝ) := by exact_mod_cast (by omega : N ≤ 2*(N-m))
  linarith only [hs, mul_le_mul_of_nonneg_left hb hε.le,
    mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α := ℝ) (N-m))]

public theorem thm7_3_brocard_proof (N : ℕ) (disc : ℤ) (hd : 1 ≤ |disc|)
    (hdisc : |disc| ≤ 4 * ((N.factorial : ℤ) + 1)) :
    Real.log |(disc : ℝ)| / 2 ≤ (Real.log ((N.factorial : ℝ) + 1) + Real.log 4) / 2 := by
  have hp : 0 < |(disc:ℝ)| := by exact_mod_cast (by omega : 0 < |disc|)
  have h := Real.log_le_log hp
    (show |(disc:ℝ)| ≤ 4 * ((N.factorial:ℝ)+1) by exact_mod_cast hdisc)
  rw [Real.log_mul (by norm_num) (by positivity)] at h
  linarith

public theorem appE_specialization_proof {R : Type*} [CommRing R] (b d : ℕ) (hd : 2 ≤ d) (A B : R)
    (f : ℕ → R[X]) (h0 : f 0 = C A * X ^ b) (h1 : f 1 = -C A + C B * X ^ b) :
    ∑ j ∈ Finset.range (d + 1), f j * (X ^ b) ^ j =
      X ^ (2 * b) * (C B + ∑ j ∈ Finset.Icc 2 d, X ^ ((j - 2) * b) * f j) := by
  let F := fun j : ℕ => f j * (X^b)^j
  have hsplit : Finset.range (d+1) = Finset.range 2 ∪ Finset.Icc 2 d := by
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdis : Disjoint (Finset.range 2) (Finset.Icc 2 d) := by
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    exact (Finset.mem_range.mp h₁).not_ge (Finset.mem_Icc.mp h₂).1
  have htail : ∑ j ∈ Finset.Icc 2 d, F j =
      X^(2*b) * ∑ j ∈ Finset.Icc 2 d, X^((j-2)*b)*f j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2 := (Finset.mem_Icc.mp hj).1
    dsimp only [F]
    rw [← mul_assoc, ← pow_add, ← add_mul, Nat.add_sub_cancel' h2, ← pow_mul,
      Nat.mul_comm b j, mul_comm]
  rw [hsplit, Finset.sum_union hdis, htail, Finset.sum_range_succ, Finset.sum_range_one, h0, h1,
    Nat.mul_comm 2 b, pow_mul]
  ring

public theorem appE_mod_proof {R : Type*} [CommRing R] (b j : ℕ) (hj : 1 ≤ j) :
    (X ^ (b + 1) - 1 : R[X]) ∣ X ^ (b + j) - X ^ (j - 1) := by
  refine ⟨X ^ (j-1), ?_⟩
  rw [sub_mul, one_mul, ← pow_add, show b + 1 + (j - 1) = b + j by omega]

end SzpiroFieldCosts
