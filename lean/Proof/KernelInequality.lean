module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.CoefficientKernel
public import Proof.KernelPositivity
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Kernel inequality, Section 3: interior and small-width exterior

These are the stated parts of Lemma 3. The large-width exterior multiplier argument and
the additional strict gain are not claimed here.
-/

@[expose] public section

namespace Proof

open Matrix

/-- Pull back an already-positive two-dimensional coefficient matrix to a finite kernel. -/
theorem quadratic_kernel_of_posSemidef {ι : Type*} [Finite ι] {A B C : ℝ}
    (h : (!![A, B; B, C] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef) (u : ι → ℝ) :
    Matrix.PosSemidef (fun i j => A + B * (u i + u j) + C * u i * u j : Matrix ι ι ℝ) := by
  have hA : 0 ≤ A := by simpa using h.diag_nonneg (i := (0 : Fin 2))
  have hC : 0 ≤ C := by simpa using h.diag_nonneg (i := (1 : Fin 2))
  have hdet : B ^ 2 ≤ A * C := by
    have hd := h.det_nonneg
    simp only [det_fin_two] at hd
    norm_num at hd
    nlinarith
  exact quadratic_kernel_posSemidef hA hC hdet u

namespace GroupParameters

variable {ι : Type*} [Finite ι] (g : GroupParameters)

/-- Equation (M) and the Schur product transfer coefficient positivity to the target residual. -/
theorem kernel_inequality_of_coefficient (r : ℝ)
    (hc : (!![g.a * g.h + (1 - g.p) * (r ^ 2 - g.h ^ 2), g.a * r;
        g.a * r, g.a * g.h + g.beta * (r ^ 2 - g.h ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) :
      Matrix ι ι ℝ) := by
  have hquad := quadratic_kernel_of_posSemidef hc u
  have hp := hquad.hadamard (g.kernelF_posSemidef u hu).1
  have heq : (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) :
      Matrix ι ι ℝ) =
      (fun i j => g.a * g.h + (1 - g.p) * (r ^ 2 - g.h ^ 2) +
        (g.a * r) * (u i + u j) + (g.a * g.h + g.beta * (r ^ 2 - g.h ^ 2)) * u i * u j) ⊙
          (fun i j => g.kernelF (u i) (u j)) := by
    ext i j
    exact g.kernel_residual_eq_quadratic r (hu i) (hu j)
  rw [heq]
  exact hp

/-- Lemma 3, interior case, on arbitrary finite collections of nodes. -/
theorem kernel_inequality_interior (r : ℝ) (hr : |r| ≤ g.h)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) :
      Matrix ι ι ℝ) := by
  exact g.kernel_inequality_of_coefficient r (g.coefficient_posSemidef_interior r hr) u hu

/-- Lemma 3, exterior case under the equivalent small-width condition a ≤ 1. -/
theorem kernel_inequality_exterior_small (r : ℝ) (hr : g.h + 2 ≤ |r|) (ha : g.a ≤ 1)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) :
      Matrix ι ι ℝ) := by
  exact g.kernel_inequality_of_coefficient r
    (g.coefficient_posSemidef_exterior_small r hr ha) u hu

end GroupParameters
end Proof
