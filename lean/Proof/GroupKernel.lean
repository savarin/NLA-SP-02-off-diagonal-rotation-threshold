module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.GroupParameters
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Scalar kernel identities, Section 3

The scalar definitions, their strict denominator bounds on the open square, and equation (M).
Positive semidefiniteness of the associated finite matrices is a separate obligation.
-/

@[expose] public section

namespace Proof.GroupParameters

variable (g : GroupParameters)

/-- The integral-friendly formula (g). -/
noncomputable def kernelG (u w : ℝ) : ℝ :=
  g.b / (1 + g.t * (1 - u ^ 2) + g.t * (1 - w ^ 2))

noncomputable def kernelPhi (u w : ℝ) : ℝ := g.p - g.beta * u * w
noncomputable def kernelF (u w : ℝ) : ℝ := 1 / (g.kernelPhi u w - g.kernelG u w)
noncomputable def kernelA (u w : ℝ) : ℝ := g.kernelG u w * g.kernelF u w
noncomputable def kernelB (u w : ℝ) : ℝ := (1 - g.kernelG u w) * g.kernelF u w

theorem t_pos : 0 < g.t := by
  unfold t
  positivity [g.a_pos, g.b_pos]

theorem one_sub_sq_pos {u : ℝ} (hu : |u| < 1) : 0 < 1 - u ^ 2 := by
  nlinarith [sq_abs u, abs_nonneg u]

theorem kernelG_denominator_pos {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    0 < 1 + g.t * (1 - u ^ 2) + g.t * (1 - w ^ 2) := by
  have h₀ := mul_pos g.t_pos (one_sub_sq_pos hu)
  have h₁ := mul_pos g.t_pos (one_sub_sq_pos hw)
  linarith

theorem kernelG_pos {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    0 < g.kernelG u w := by
  exact div_pos g.b_pos (g.kernelG_denominator_pos hu hw)

theorem kernelG_lt_b {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    g.kernelG u w < g.b := by
  unfold kernelG
  rw [div_lt_iff₀ (g.kernelG_denominator_pos hu hw)]
  have h₀ := mul_pos g.t_pos (one_sub_sq_pos hu)
  have h₁ := mul_pos g.t_pos (one_sub_sq_pos hw)
  have h₂ := mul_pos g.b_pos (add_pos h₀ h₁)
  nlinarith

theorem kernelF_denominator_pos {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    0 < g.kernelPhi u w - g.kernelG u w := by
  have huw : u * w < 1 := by
    have h₀ := abs_mul u w
    have h₁ : |u| * |w| < 1 := by nlinarith [abs_nonneg u, abs_nonneg w]
    nlinarith [le_abs_self (u * w)]
  have hβ := mul_lt_mul_of_pos_left huw g.beta_pos
  have hG := g.kernelG_lt_b hu hw
  dsimp only [kernelPhi, p]
  nlinarith

theorem kernelF_pos {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    0 < g.kernelF u w := by
  exact one_div_pos.mpr (g.kernelF_denominator_pos hu hw)

theorem kernelF_inverse {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    (g.kernelPhi u w - g.kernelG u w) * g.kernelF u w = 1 := by
  unfold kernelF
  exact mul_one_div_cancel (g.kernelF_denominator_pos hu hw).ne'

theorem kernelA_add_kernelB (u w : ℝ) :
    g.kernelA u w + g.kernelB u w = g.kernelF u w := by
  unfold kernelA kernelB
  ring

theorem kernelB_identity {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    g.kernelB u w = 1 + (1 - g.p + g.beta * u * w) * g.kernelF u w := by
  have hi := g.kernelF_inverse hu hw
  dsimp only [kernelPhi] at hi
  dsimp only [kernelB]
  linear_combination hi

/-- The equation displayed as (M), before applying positivity. -/
theorem kernel_residual_eq_quadratic (r : ℝ) {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    ((r + g.a * u) * (r + g.a * w) - 3 / 4) * g.kernelF u w +
      (g.H ^ 2 - r ^ 2) * g.kernelA u w - (r ^ 2 - g.H ^ 2) =
      (g.a * g.h + (1 - g.p) * (r ^ 2 - g.h ^ 2) + g.a * r * (u + w) +
        (g.a * g.h + g.beta * (r ^ 2 - g.h ^ 2)) * u * w) * g.kernelF u w := by
  have hi := g.kernelF_inverse hu hw
  have h₀ := g.kernel_numerator
  have h₁ := g.kernel_cross
  dsimp only [kernelPhi] at hi
  dsimp only [kernelA]
  dsimp only [H, L] at h₀ h₁ ⊢
  linear_combination (r ^ 2 - (g.h + 1) ^ 2) * hi +
    g.kernelF u w * h₀ + u * w * g.kernelF u w * h₁

/-- The closed-form denominator in (param2), derived from the integral-friendly definition. -/
theorem kernelG_mul_closed_denominator {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    g.kernelG u w * (g.H ^ 2 + 3 / 4 - g.a ^ 2 * (u ^ 2 + w ^ 2) / 2) = 3 / 4 := by
  have hconst := g.g_denominator
  dsimp only [L] at hconst
  have hD : g.b * (g.H ^ 2 + 3 / 4 - g.a ^ 2 * (u ^ 2 + w ^ 2) / 2) =
      (3 / 4) * (1 + g.t * (1 - u ^ 2) + g.t * (1 - w ^ 2)) := by
    dsimp only [t]
    linear_combination g.b * hconst + g.relation
  dsimp only [kernelG]
  rw [div_mul_eq_mul_div, hD,
    mul_div_cancel_right₀ _ (g.kernelG_denominator_pos hu hw).ne']

/-- Agreement with the rational formula for g in (param2). -/
theorem kernelG_closedFormula {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    g.kernelG u w = (3 / 4) /
      (g.H ^ 2 + 3 / 4 - g.a ^ 2 * (u ^ 2 + w ^ 2) / 2) := by
  have hgD := g.kernelG_mul_closed_denominator hu hw
  have hD : 0 < g.H ^ 2 + 3 / 4 - g.a ^ 2 * (u ^ 2 + w ^ 2) / 2 := by
    nlinarith [g.kernelG_pos hu hw]
  exact (eq_div_iff hD.ne').mpr hgD

/-- The last identity in (ids), used to pair the Gram inequalities. -/
theorem kernelAB_identity {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    (3 / 4) * g.kernelB u w =
      (g.H ^ 2 - g.a ^ 2 * (u ^ 2 + w ^ 2) / 2) * g.kernelA u w := by
  have hgD := g.kernelG_mul_closed_denominator hu hw
  dsimp only [kernelA, kernelB]
  linear_combination -g.kernelF u w * hgD

end Proof.GroupParameters
