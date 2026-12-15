module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.WeightedCancellation
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# The last inequality in (penalty), Section 5

A weighted norm expansion and finite Cauchy–Schwarz give the square-root budget.
The group and reciprocal estimates are assembled in QuantitativePenalty and CanonicalDistribution.
-/

@[expose] public section

namespace Proof

open scoped BigOperators

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The square-root bound on the mixed term in a weighted squared-norm expansion. -/
theorem weighted_mixed_norm_le (τ : ι → ℝ) (hτ : ∀ s, 0 ≤ τ s) (ξ y : ι → E) :
    (∑ s, τ s * ‖ξ s‖ * ‖y s‖) ≤
      Real.sqrt ((∑ s, τ s * ‖ξ s‖ ^ 2) * (∑ s, τ s * ‖y s‖ ^ 2)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s => Real.sqrt (τ s) * ‖ξ s‖) (fun s => Real.sqrt (τ s) * ‖y s‖)
  have hprod (s : ι) : (Real.sqrt (τ s) * ‖ξ s‖) * (Real.sqrt (τ s) * ‖y s‖) =
      τ s * ‖ξ s‖ * ‖y s‖ := by
    calc _ = (Real.sqrt (τ s)) ^ 2 * ‖ξ s‖ * ‖y s‖ := by ring
      _ = _ := by rw [Real.sq_sqrt (hτ s)]
  have hsq (z : ι → E) (s : ι) : (Real.sqrt (τ s) * ‖z s‖) ^ 2 = τ s * ‖z s‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hτ s)]
  simp_rw [hprod, hsq] at hcs
  have hZ : 0 ≤ ∑ s, τ s * ‖ξ s‖ ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hτ s) (sq_nonneg _)
  have hY : 0 ≤ ∑ s, τ s * ‖y s‖ ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hτ s) (sq_nonneg _)
  have hP : 0 ≤ ∑ s, τ s * ‖ξ s‖ * ‖y s‖ :=
    Finset.sum_nonneg fun s _ => mul_nonneg (mul_nonneg (hτ s) (norm_nonneg _)) (norm_nonneg _)
  nlinarith [Real.sq_sqrt (mul_nonneg hZ hY),
    Real.sqrt_nonneg ((∑ s, τ s * ‖ξ s‖ ^ 2) * (∑ s, τ s * ‖y s‖ ^ 2))]

/-- `Z − Σ τ_s‖y_s−ξ_s‖² ≤ 2√(ZY)`, with exactly the paper's weighted masses. -/
theorem penalty_upper_bound (τ : ι → ℝ) (hτ : ∀ s, 0 ≤ τ s) (ξ y : ι → E) :
    (∑ s, τ s * ‖ξ s‖ ^ 2) - (∑ s, τ s * ‖y s - ξ s‖ ^ 2) ≤
      2 * Real.sqrt ((∑ s, τ s * ‖ξ s‖ ^ 2) * (∑ s, τ s * ‖y s‖ ^ 2)) := by
  have hpoint (s : ι) : τ s * ‖ξ s‖ ^ 2 - τ s * ‖y s - ξ s‖ ^ 2 ≤
      2 * (τ s * ‖ξ s‖ * ‖y s‖) := by
    have hn := abs_norm_sub_norm_le (ξ s) (y s)
    have hsq := pow_le_pow_left₀ (abs_nonneg (‖ξ s‖ - ‖y s‖)) hn 2
    rw [sq_abs, norm_sub_rev] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq (hτ s)
    nlinarith [mul_nonneg (hτ s) (sq_nonneg ‖y s‖)]
  have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hpoint s)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (weighted_mixed_norm_le τ hτ ξ y) (by norm_num))

end Proof
