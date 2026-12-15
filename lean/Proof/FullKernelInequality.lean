module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.HardKernel
public import Proof.ExteriorKernel
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-! The complete finite kernel inequality and its strict exterior gain, Section 3. -/

@[expose] public section

namespace Proof.GroupParameters

open Matrix

variable {ι : Type*} [Finite ι] (g : GroupParameters)

/-- Lemma 3, the full strict exterior gain for either sign of r. -/
theorem kernel_inequality_gain (r : ℝ) (hr : g.h + 2 ≤ |r|)
    (hextra : 6 ≤ g.L ^ 2 ∨ g.h + 3 ≤ |r|) (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) -
          (1 / 100) * g.kernelF (u i) (u j) : Matrix ι ι ℝ) := by
  let m := r ^ 2 - g.h ^ 2
  have hr₂ : r ^ 2 = g.h ^ 2 + m := by dsimp [m]; ring
  have ha : g.a < |r| := by dsimp [a]; linarith [g.b_le_half]
  have hm₀ : 2 * g.L + 2 ≤ m := by
    dsimp [m, L]
    nlinarith [sq_abs r, abs_nonneg r, g.h_nonneg]
  have hquad : Matrix.PosSemidef (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) := by
    by_cases hlarge : 6 ≤ g.L ^ 2
    · by_cases hm : g.L * (g.L + 1) ≤ m
      · exact g.far_exterior_quadratic_gain r m hr₂ hlarge hm u hu
      · exact g.hard_quadratic_kernel_gain r m ha hr₂ hlarge hm₀ (by nlinarith) u hu
    · have hsmall : g.L ^ 2 ≤ 6 := (lt_of_not_ge hlarge).le
      have hfar : g.h + 3 ≤ |r| := hextra.resolve_left hlarge
      exact g.quadratic_gain_of_coefficient r m
        (g.coefficient_small_exterior_gain r m hr₂ hsmall hfar) u hu
  have heq : (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) -
          (1 / 100) * g.kernelF (u i) (u j) : Matrix ι ι ℝ) =
      (fun i j => (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
        Matrix ι ι ℝ) := by
    ext i j
    rw [g.kernel_residual_eq_quadratic r (hu i) (hu j)]
    change _ = (g.a * g.h + (1 - g.p) * (r ^ 2 - g.h ^ 2) + g.a * r * (u i + u j) +
      (g.a * g.h + g.beta * (r ^ 2 - g.h ^ 2)) * u i * u j - 1 / 100) * g.kernelF (u i) (u j)
    ring
  rw [heq]
  exact hquad

/-- Lemma 3, the full kernel inequality in both the interior and exterior ranges. -/
theorem kernel_inequality (r : ℝ) (hr : |r| ≤ g.h ∨ g.h + 2 ≤ |r|)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) :
      Matrix ι ι ℝ) := by
  rcases hr with hint | hext
  · exact g.kernel_inequality_interior r hint u hu
  · by_cases hlarge : 6 ≤ g.L ^ 2
    · let R : Matrix ι ι ℝ := fun i j =>
        ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
          (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2)
      let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
      have hgain := g.kernel_inequality_gain r hext (Or.inl hlarge) u hu
      change (R - (1 / 100 : ℝ) • F).PosSemidef at hgain
      have h := hgain.add ((g.kernelF_posSemidef u hu).1.smul (by norm_num : (0 : ℝ) ≤ 1 / 100))
      change ((R - (1 / 100 : ℝ) • F) + (1 / 100 : ℝ) • F).PosSemidef at h
      rw [sub_add_cancel] at h
      exact h
    · have ha : g.a ≤ 1 := by nlinarith [g.L_sq, g.a_pos, lt_of_not_ge hlarge]
      exact g.kernel_inequality_exterior_small r hext ha u hu

end Proof.GroupParameters
