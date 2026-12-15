module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.GroupKernel
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Positivity from the Laplace representation, equation (g)

Finite sums commute with the scalar integrals. The integrand is a positive rank-one matrix,
and its integral is the Cauchy kernel `1/(1+x_i+x_j)`. This is the manuscript's argument.
-/

@[expose] public section

namespace Proof

open Matrix MeasureTheory Set

variable {ι : Type*} [Finite ι]

/-- Entrywise integration preserves positivity for finite real matrices. -/
theorem posSemidef_integral_real (F : ℝ → Matrix ι ι ℝ) (μ : Measure ℝ)
    (hF : ∀ i j, Integrable (fun s => F s i j) μ) (hp : ∀ s, (F s).PosSemidef) :
    Matrix.PosSemidef (fun i j => ∫ s, F s i j ∂μ) := by
  let := Fintype.ofFinite ι
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    intro i j
    simp only [star_trivial]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by simpa using (hp s).isHermitian.apply i j
  · intro v
    have heq : star v ⬝ᵥ ((fun i j => ∫ s, F s i j ∂μ) *ᵥ v) =
        ∫ s, star v ⬝ᵥ (F s *ᵥ v) ∂μ := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        ((hF i j).mul_const (v j)).const_mul (v i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum _ fun j _ => ((hF i j).mul_const (v j)).const_mul (v i)]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_mul_const]
    rw [heq]
    exact integral_nonneg fun s => (hp s).dotProduct_mulVec_nonneg v

/-- A finite Cauchy kernel with nonnegative coordinates is positive semidefinite. -/
theorem cauchy_kernel_posSemidef (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    Matrix.PosSemidef (fun i j => 1 / (1 + x i + x j) : Matrix ι ι ℝ) := by
  classical
  let F : ℝ → Matrix ι ι ℝ := fun s i j => Real.exp (-(1 + x i + x j) * s)
  have hneg (i j : ι) : -(1 + x i + x j) < 0 := by linarith [hx i, hx j]
  have hF (i j : ι) : IntegrableOn (fun s => F s i j) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (hneg i j) 0
  have hp (s : ℝ) : (F s).PosSemidef := by
    let v : ι → ℝ := fun i => Real.exp (-(x i) * s)
    have hv := (posSemidef_vecMulVec_self_star v).smul (Real.exp_pos (-s)).le
    have heq : F s = Real.exp (-s) • vecMulVec v (star v) := by
      ext i j
      change Real.exp (-(1 + x i + x j) * s) =
        Real.exp (-s) * (Real.exp (-(x i) * s) * Real.exp (-(x j) * s))
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact hv
  have hInt := posSemidef_integral_real F (volume.restrict (Ioi 0)) hF hp
  have heq : (fun i j => ∫ s in Ioi 0, F s i j) =
      (fun i j => 1 / (1 + x i + x j) : Matrix ι ι ℝ) := by
    funext i j
    change (∫ s in Ioi 0, Real.exp (-(1 + x i + x j) * s)) = _
    rw [integral_exp_mul_Ioi (hneg i j) 0]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  rw [heq] at hInt
  exact hInt

namespace GroupParameters

/-- Positivity of the kernel g on every finite selection of points of the open square. -/
theorem kernelG_posSemidef (g : GroupParameters) (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j => g.kernelG (u i) (u j) : Matrix ι ι ℝ) := by
  let x : ι → ℝ := fun i => g.t * (1 - u i ^ 2)
  have hx (i : ι) : 0 ≤ x i := (mul_pos g.t_pos (one_sub_sq_pos (hu i))).le
  have hc := (cauchy_kernel_posSemidef x hx).smul g.b_pos.le
  have heq : (fun i j => g.kernelG (u i) (u j) : Matrix ι ι ℝ) =
      g.b • (fun i j => 1 / (1 + x i + x j) : Matrix ι ι ℝ) := by
    ext i j
    simp [kernelG, x, smul_eq_mul, div_eq_mul_inv]
  rw [heq]
  exact hc

end GroupParameters
end Proof
