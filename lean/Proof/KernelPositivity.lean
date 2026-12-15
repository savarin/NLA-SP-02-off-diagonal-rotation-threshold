module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.LaplaceKernel
public import Proof.GeometricKernel
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Positivity of the three group kernels, Section 3

The Laplace and geometric representations give F ≥ 1/p and B ≥ 1/p as kernel inequalities.
The product of g and F is positive by the Schur product theorem.
-/

@[expose] public section

namespace Proof

open Matrix

/-- A nonnegative constant kernel, distinct from a multiple of the identity matrix. -/
theorem constant_kernel_posSemidef {ι : Type*} (c : ℝ) (hc : 0 ≤ c) :
    Matrix.PosSemidef (fun _ _ : ι => c : Matrix ι ι ℝ) := by
  have h := (posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))).smul hc
  have heq : (fun _ _ : ι => c : Matrix ι ι ℝ) =
      c • vecMulVec (fun _ : ι => (1 : ℝ)) (star (fun _ : ι => (1 : ℝ))) := by
    ext i j
    simp [vecMulVec, smul_eq_mul]
  rw [heq]
  exact h

namespace GroupParameters

variable {ι : Type*} [Finite ι] (g : GroupParameters) (u : ι → ℝ) (hu : ∀ i, |u i| < 1)

omit [Finite ι] in
/-- The rank-one part βuw is positive. -/
theorem beta_kernel_posSemidef :
    Matrix.PosSemidef (fun i j => g.beta * u i * u j : Matrix ι ι ℝ) := by
  have h := (posSemidef_vecMulVec_self_star u).smul g.beta_pos.le
  have heq : (fun i j => g.beta * u i * u j : Matrix ι ι ℝ) =
      g.beta • vecMulVec u (star u) := by
    ext i j
    simp [vecMulVec, smul_eq_mul, mul_assoc]
  rw [heq]
  exact h

include hu

/-- The kernel in the numerator of the geometric series is positive. -/
theorem geometric_numerator_posSemidef :
    Matrix.PosSemidef (fun i j => g.beta * u i * u j + g.kernelG (u i) (u j) :
      Matrix ι ι ℝ) := by
  exact (g.beta_kernel_posSemidef u).add (g.kernelG_posSemidef u hu)

omit [Finite ι] in
/-- The geometric series converges at every entry of the open square. -/
theorem geometric_numerator_abs_lt (i j : ι) :
    |g.beta * u i * u j + g.kernelG (u i) (u j)| < g.p := by
  have huv : |u i| * |u j| < 1 := by nlinarith [abs_nonneg (u i), abs_nonneg (u j), hu i, hu j]
  have hβ : |g.beta * u i * u j| < g.beta := by
    rw [abs_mul, abs_mul, abs_of_pos g.beta_pos]
    nlinarith [mul_lt_mul_of_pos_left huv g.beta_pos]
  have hG := g.kernelG_lt_b (hu i) (hu j)
  calc |g.beta * u i * u j + g.kernelG (u i) (u j)|
      ≤ |g.beta * u i * u j| + |g.kernelG (u i) (u j)| := abs_add_le _ _
    _ < g.beta + g.b := by rw [abs_of_pos (g.kernelG_pos (hu i) (hu j))]; linarith
    _ = g.p := by dsimp [p]; ring

/-- F and its remainder after subtracting the constant kernel 1/p are positive. -/
theorem kernelF_posSemidef :
    Matrix.PosSemidef (fun i j => g.kernelF (u i) (u j) : Matrix ι ι ℝ) ∧
      Matrix.PosSemidef ((fun i j => g.kernelF (u i) (u j)) -
        (fun _ _ => 1 / g.p) : Matrix ι ι ℝ) := by
  let H : Matrix ι ι ℝ := fun i j => g.beta * u i * u j + g.kernelG (u i) (u j)
  have h := reciprocal_kernel_posSemidef g.p g.p_pos H
    (g.geometric_numerator_posSemidef u hu) (g.geometric_numerator_abs_lt u hu)
  have heq : (fun i j => 1 / (g.p - H i j) : Matrix ι ι ℝ) =
      (fun i j => g.kernelF (u i) (u j) : Matrix ι ι ℝ) := by
    ext i j
    unfold kernelF kernelPhi
    congr 1
    dsimp [H]
    ring
  rw [heq] at h
  exact h

/-- A = gF is positive. -/
theorem kernelA_posSemidef :
    Matrix.PosSemidef (fun i j => g.kernelA (u i) (u j) : Matrix ι ι ℝ) := by
  exact (g.kernelG_posSemidef u hu).hadamard (g.kernelF_posSemidef u hu).1

/-- The lower bound for B in (ids), including the constant term. -/
theorem kernelB_sub_const_posSemidef :
    Matrix.PosSemidef ((fun i j => g.kernelB (u i) (u j)) -
      (fun _ _ => 1 / g.p) : Matrix ι ι ℝ) := by
  let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
  let B : Matrix ι ι ℝ := fun i j => g.kernelB (u i) (u j)
  let J : Matrix ι ι ℝ := fun _ _ => 1 / g.p
  let R : Matrix ι ι ℝ := fun i j => g.beta * u i * u j
  have h₀ := (g.kernelF_posSemidef u hu).2.smul
    (show 0 ≤ 1 - g.p by linarith [g.p_le_three_quarters])
  have h₁ := (g.beta_kernel_posSemidef u).hadamard (g.kernelF_posSemidef u hu).1
  have heq : B - J =
      (1 - g.p) • (F - J) + R ⊙ F := by
    ext i j
    change g.kernelB (u i) (u j) - 1 / g.p =
      (1 - g.p) * (g.kernelF (u i) (u j) - 1 / g.p) +
        (g.beta * u i * u j) * g.kernelF (u i) (u j)
    rw [g.kernelB_identity (hu i) (hu j)]
    field_simp [g.p_pos.ne']
    ring
  change (B - J).PosSemidef
  rw [heq]
  exact h₀.add h₁

/-- B is positive, as well as dominating the constant kernel 1/p. -/
theorem kernelB_posSemidef :
    Matrix.PosSemidef (fun i j => g.kernelB (u i) (u j) : Matrix ι ι ℝ) := by
  let B : Matrix ι ι ℝ := fun i j => g.kernelB (u i) (u j)
  let J : Matrix ι ι ℝ := fun _ _ => 1 / g.p
  have h := (g.kernelB_sub_const_posSemidef u hu).add
    (constant_kernel_posSemidef (ι := ι) (1 / g.p) (one_div_pos.mpr g.p_pos).le)
  change ((B - J) + J).PosSemidef at h
  rw [sub_add_cancel] at h
  exact h

end GroupParameters
end Proof
