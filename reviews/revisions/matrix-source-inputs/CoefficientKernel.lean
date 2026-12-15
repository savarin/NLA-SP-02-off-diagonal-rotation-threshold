module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.GroupParameters
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Quadratic coefficient kernel, Section 3

The positive quadratic coefficient matrix in the interior and the small-width exterior case.
The hard exterior multiplier estimate and positivity of the reciprocal kernel remain separate.
-/

@[expose] public section

namespace Proof

open Matrix

/-- The elementary two-dimensional quadratic-form criterion, including a zero diagonal entry. -/
theorem quadratic_nonneg_of_det {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdet : B ^ 2 ≤ A * C) (x y : ℝ) :
    0 ≤ A * x ^ 2 + 2 * B * x * y + C * y ^ 2 := by
  rcases eq_or_lt_of_le hA with hzero | hpos
  · have hB : B = 0 := by nlinarith [sq_nonneg B]
    rw [← hzero, hB]
    nlinarith [mul_nonneg hC (sq_nonneg y)]
  · have hd := mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg y)
    have hs := sq_nonneg (A * x + B * y)
    have heq : A * (A * x ^ 2 + 2 * B * x * y + C * y ^ 2) =
        (A * x + B * y) ^ 2 + (A * C - B ^ 2) * y ^ 2 := by ring
    exact nonneg_of_mul_nonneg_right (by rw [heq]; linarith) hpos

/-- The coefficient matrix is positive semidefinite under the ordinary determinant test. -/
theorem two_by_two_posSemidef {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdet : B ^ 2 ≤ A * C) : (!![A, B; B, C] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x
    simpa [dotProduct, mulVec, Fin.sum_univ_two, pow_two, mul_add, add_mul,
      mul_assoc, mul_left_comm, mul_comm, two_mul, add_assoc] using
      quadratic_nonneg_of_det hA hC hdet (x 0) (x 1)

/-- Pulling the coefficient matrix back along the columns `(1,u_i)` gives a positive kernel. -/
theorem quadratic_kernel_posSemidef {ι : Type*} [Finite ι]
    {A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hdet : B ^ 2 ≤ A * C) (u : ι → ℝ) :
    Matrix.PosSemidef (fun i j => A + B * (u i + u j) + C * u i * u j : Matrix ι ι ℝ) := by
  let := Fintype.ofFinite ι
  let U : Matrix (Fin 2) ι ℝ := fun i j => if i = 0 then 1 else u j
  have hp := (two_by_two_posSemidef hA hC hdet).conjTranspose_mul_mul_same U
  have heq : (U.conjTranspose * (!![A, B; B, C] : Matrix (Fin 2) (Fin 2) ℝ) * U :
      Matrix ι ι ℝ) =
      (fun i j => A + B * (u i + u j) + C * u i * u j) := by
    ext i j
    change (∑ k : Fin 2, (∑ l : Fin 2,
      U l i * (!![A, B; B, C] : Matrix (Fin 2) (Fin 2) ℝ) l k) * U k j) = _
    simp [U, Fin.sum_univ_two]
    ring
  rw [heq] at hp
  exact hp

namespace GroupParameters

variable (g : GroupParameters)

/-- The estimate used to make the interior lower-right coefficient nonnegative. -/
theorem h_mul_beta_le : g.h * g.beta ≤ g.a / 4 := by
  rw [beta, ← mul_div_assoc, div_le_iff₀ g.L_pos]
  have hL : 2 * g.h ≤ g.L := by dsimp [L]; linarith
  have h₀ := mul_le_mul_of_nonneg_right hL (mul_nonneg g.a_pos.le g.b_pos.le)
  have h₁ := mul_le_mul_of_nonneg_left g.b_le_half g.a_pos.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ g.L_pos.le
  nlinarith

/-- The coefficient matrix in equation (M) is positive in the interior case. -/
theorem coefficient_posSemidef_interior (r : ℝ) (hr : |r| ≤ g.h) :
    (!![g.a * g.h + (1 - g.p) * (r ^ 2 - g.h ^ 2), g.a * r;
       g.a * r, g.a * g.h + g.beta * (r ^ 2 - g.h ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hp : 0 ≤ 1 - g.p := by linarith [g.p_le_three_quarters]
  have hm : r ^ 2 - g.h ^ 2 ≤ 0 := by nlinarith [sq_abs r, abs_nonneg r, g.h_nonneg]
  apply two_by_two_posSemidef
  · have h₀ := mul_nonneg hp (sq_nonneg r)
    have h₁ := mul_nonneg g.h_nonneg
      (add_nonneg g.b_pos.le (mul_nonneg g.p_pos.le g.h_nonneg))
    dsimp only [a] at *
    nlinarith
  · have h₀ := mul_nonneg g.beta_pos.le (sq_nonneg r)
    have h₁ := mul_nonneg g.h_nonneg (sub_nonneg.mpr (g.h_mul_beta_le.trans
      (by linarith [g.a_pos] : g.a / 4 ≤ g.a)))
    nlinarith
  · have hinner : (1 - g.p) * g.beta * (r ^ 2 - g.h ^ 2) - g.a * g.b * g.H ≤ 0 := by
      have h₀ := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp g.beta_pos.le) hm
      have h₁ := mul_pos (mul_pos g.a_pos g.b_pos) g.H_pos
      linarith
    have hprod := mul_nonneg_of_nonpos_of_nonpos hm hinner
    have hdet := g.coefficient_determinant (r ^ 2 - g.h ^ 2)
    nlinarith [hdet]

/-- In the small-width exterior case the same coefficient matrix suffices. -/
theorem coefficient_posSemidef_exterior_small (r : ℝ) (hr : g.h + 2 ≤ |r|)
    (ha : g.a ≤ 1) :
    (!![g.a * g.h + (1 - g.p) * (r ^ 2 - g.h ^ 2), g.a * r;
       g.a * r, g.a * g.h + g.beta * (r ^ 2 - g.h ^ 2)] :
      Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hp : 0 ≤ 1 - g.p := by linarith [g.p_le_three_quarters]
  have hm : 4 * g.H ≤ r ^ 2 - g.h ^ 2 := by
    dsimp only [H]
    nlinarith [sq_abs r, abs_nonneg r, g.h_nonneg]
  have hm₀ : 0 ≤ r ^ 2 - g.h ^ 2 := by linarith [g.H_pos]
  have hsmall : g.L ≤ 4 * (1 - g.p) := by
    have heq := g.small_L_numerator
    have hprod := mul_nonneg g.h_nonneg (sub_nonneg.mpr ha)
    nlinarith [g.L_pos]
  have hbound : g.L * g.H ≤ (1 - g.p) * (r ^ 2 - g.h ^ 2) := by
    have h₀ := mul_le_mul_of_nonneg_right hsmall g.H_pos.le
    have h₁ := mul_le_mul_of_nonneg_left hm hp
    nlinarith
  have hbeta : g.L * g.beta = g.a * g.b := by
    rw [beta, mul_div_cancel₀ _ g.L_pos.ne']
  have hinner : 0 ≤ (1 - g.p) * g.beta * (r ^ 2 - g.h ^ 2) - g.a * g.b * g.H := by
    have h₀ := mul_le_mul_of_nonneg_right hbound g.beta_pos.le
    nlinarith [hbeta]
  apply two_by_two_posSemidef
  · exact add_nonneg (mul_nonneg g.a_pos.le g.h_nonneg) (mul_nonneg hp hm₀)
  · exact add_nonneg (mul_nonneg g.a_pos.le g.h_nonneg) (mul_nonneg g.beta_pos.le hm₀)
  · have hprod := mul_nonneg hm₀ hinner
    have hdet := g.coefficient_determinant (r ^ 2 - g.h ^ 2)
    nlinarith [hdet]

end GroupParameters
end Proof
