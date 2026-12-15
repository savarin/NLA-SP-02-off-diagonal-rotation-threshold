module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Weighted Cauchy–Schwarz in the cancellation argument, Section 5

The interval geometry supplies the reciprocal-weight budget. This file proves precisely
how that budget yields (telineq), for vectors in an arbitrary normed additive group.
-/

@[expose] public section

namespace Proof

open scoped BigOperators

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The reciprocal-weight form of the finite weighted Cauchy–Schwarz inequality. -/
theorem weighted_sum_norm_sq_le (w : ι → ℝ) (hw : ∀ i, 0 < w i) (ξ : ι → E) :
    ‖∑ i, ξ i‖ ^ 2 ≤ (∑ i, 1 / w i) * (∑ i, w i * ‖ξ i‖ ^ 2) := by
  have hsqrt (i : ι) : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i => Real.sqrt (w i) * ‖ξ i‖) (g := fun i => (Real.sqrt (w i))⁻¹)
  have hprod (i : ι) : (Real.sqrt (w i) * ‖ξ i‖) * (Real.sqrt (w i))⁻¹ = ‖ξ i‖ := by
    field_simp [(hsqrt i).ne']
  have hcost (i : ι) : (Real.sqrt (w i) * ‖ξ i‖) ^ 2 = w i * ‖ξ i‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (hw i).le]
  have hrecip (i : ι) : ((Real.sqrt (w i))⁻¹) ^ 2 = 1 / w i := by
    rw [inv_pow, Real.sq_sqrt (hw i).le, one_div]
  simp_rw [hprod, hcost, hrecip] at hcs
  have hnorm : ‖∑ i, ξ i‖ ≤ ∑ i, ‖ξ i‖ := norm_sum_le _ _
  have hnormsq : ‖∑ i, ξ i‖ ^ 2 ≤ (∑ i, ‖ξ i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  nlinarith [hcs]

/-- A reciprocal budget turns the preceding estimate into the gain in (telineq). -/
theorem weighted_cancellation_of_reciprocal (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (ξ : ι → E) (γ : ℝ) (hγ : 0 < γ) (hrecip : (∑ i, 1 / w i) ≤ 1 / γ) :
    γ * ‖∑ i, ξ i‖ ^ 2 ≤ ∑ i, w i * ‖ξ i‖ ^ 2 := by
  have hcost : 0 ≤ ∑ i, w i * ‖ξ i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  calc γ * ‖∑ i, ξ i‖ ^ 2
      ≤ γ * ((∑ i, 1 / w i) * (∑ i, w i * ‖ξ i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (weighted_sum_norm_sq_le w hw ξ) hγ.le
    _ ≤ γ * ((1 / γ) * (∑ i, w i * ‖ξ i‖ ^ 2)) := by gcongr
    _ = ∑ i, w i * ‖ξ i‖ ^ 2 := by field_simp

end Proof
