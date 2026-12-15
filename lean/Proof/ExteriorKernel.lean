module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.KernelInequality
public import Proof.HardRangeConstants
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-! The far exterior coefficient estimate and gain, Section 3. -/

@[expose] public section

namespace Proof

open Matrix

/-- A positive lower-right pivot gives the shifted determinant test. -/
theorem shifted_two_by_two_posSemidef (A B C ε : ℝ) (hC : 0 < C)
    (hdet : ε * C ≤ A * C - B ^ 2) :
    (!![A - ε, B; B, C] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hA : 0 ≤ A - ε := by
    by_contra h
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge h) hC
    nlinarith [sq_nonneg B]
  exact two_by_two_posSemidef hA hC.le (by nlinarith)

namespace GroupParameters

variable (g : GroupParameters)

theorem b_mul_L_ge_half : 1 / 2 ≤ g.b * g.L := by
  have hroot := g.relation
  change g.b * (g.L + g.b) = 3 / 4 at hroot
  nlinarith [g.b_le_half, g.b_pos]

theorem coefficient_determinant_factored (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m) :
    (g.a * g.h + (1 - g.p) * m) * (g.a * g.h + g.beta * m) - (g.a * r) ^ 2 =
      g.beta * m * ((1 - g.p) * m - g.L * g.H) := by
  have hβ : g.L * g.beta = g.a * g.b := by
    rw [beta, mul_div_cancel₀ _ g.L_pos.ne']
  rw [mul_pow, hr, g.coefficient_determinant]
  linear_combination m * g.H * hβ

/-- The far exterior coefficient matrix has the strict gain whenever L² ≥ 6. -/
theorem coefficient_far_exterior_gain (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m)
    (hlarge : 6 ≤ g.L ^ 2) (hm : g.L * (g.L + 1) ≤ m) :
    (!![g.a * g.h + (1 - g.p) * m - 1 / 100, g.a * r;
       g.a * r, g.a * g.h + g.beta * m] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have hm₀ : 0 < m := (mul_pos g.L_pos (by linarith [g.L_pos])).trans_le hm
  have hp : g.p ≤ 9 / 20 := by
    linarith [g.p_le_three_halves_b, g.b_lt_three_tenths hlarge]
  have hLH : g.L * g.H ≤ m / 2 := by
    dsimp only [L, H] at hm ⊢
    nlinarith
  have hN : m / 20 ≤ (1 - g.p) * m - g.L * g.H := by
    have h := mul_le_mul_of_nonneg_right hp hm₀.le
    nlinarith
  have hhm : g.h ≤ g.b * m := by
    have h₀ := mul_le_mul_of_nonneg_left hm g.b_pos.le
    have h₁ := mul_le_mul_of_nonneg_right g.b_mul_L_ge_half
      (show 0 ≤ g.L + 1 by linarith [g.L_pos])
    have hh : g.h = (g.L - 1) / 2 := by dsimp [L]; ring
    rw [hh]
    nlinarith
  have hCbound : g.a * g.h + g.beta * m ≤ g.beta * m * (1 + g.L) := by
    have h := mul_le_mul_of_nonneg_left hhm g.a_pos.le
    have hβ : g.L * g.beta = g.a * g.b := by
      rw [beta, mul_div_cancel₀ _ g.L_pos.ne']
    have hβm := congrArg (fun z => z * m) hβ
    nlinarith
  have hNC : (1 / 100) * (1 + g.L) ≤ (1 - g.p) * m - g.L * g.H := by
    nlinarith [g.L_pos]
  have hdet : (1 / 100) * (g.a * g.h + g.beta * m) ≤
      (g.a * g.h + (1 - g.p) * m) * (g.a * g.h + g.beta * m) - (g.a * r) ^ 2 := by
    rw [g.coefficient_determinant_factored r m hr]
    have h := mul_le_mul_of_nonneg_left hNC (mul_pos g.beta_pos hm₀).le
    nlinarith
  apply shifted_two_by_two_posSemidef _ _ _ _ ?_ hdet
  exact add_pos_of_nonneg_of_pos (mul_nonneg g.a_pos.le g.h_nonneg) (mul_pos g.beta_pos hm₀)

/-- The far exterior gain on every finite selection of nodes, for either sign of r. -/
theorem far_exterior_quadratic_gain {ι : Type*} [Finite ι] (r m : ℝ)
    (hr : r ^ 2 = g.h ^ 2 + m) (hlarge : 6 ≤ g.L ^ 2) (hm : g.L * (g.L + 1) ≤ m)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) := by
  have hc := quadratic_kernel_of_posSemidef (g.coefficient_far_exterior_gain r m hr hlarge hm) u
  have hp := hc.hadamard (g.kernelF_posSemidef u hu).1
  have heq : (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) =
      (fun i j => g.a * g.h + (1 - g.p) * m - 1 / 100 +
        (g.a * r) * (u i + u j) + (g.a * g.h + g.beta * m) * u i * u j) ⊙
          (fun i j => g.kernelF (u i) (u j)) := by
    ext i j
    change _ = (g.a * g.h + (1 - g.p) * m - 1 / 100 +
      (g.a * r) * (u i + u j) + (g.a * g.h + g.beta * m) * u i * u j) * g.kernelF (u i) (u j)
    ring
  rw [heq]
  exact hp

/-- The small-width far exterior coefficient matrix also has the strict gain. -/
theorem coefficient_small_exterior_gain (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m)
    (hsmall : g.L ^ 2 ≤ 6) (hfar : g.h + 3 ≤ |r|) :
    (!![g.a * g.h + (1 - g.p) * m - 1 / 100, g.a * r;
       g.a * r, g.a * g.h + g.beta * m] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  have ha : g.a ≤ 1 := by nlinarith [g.L_sq, g.a_pos]
  have hh : g.h ≤ 1 := by dsimp [a] at ha; linarith [g.b_pos]
  have hL : g.L ≤ 5 / 2 := by nlinarith [g.L_pos]
  have hb : 1 / 4 ≤ g.b := by
    by_contra h
    have hb₀ : g.b ≤ 1 / 4 := le_of_lt (lt_of_not_ge h)
    have hBL : g.b * g.L ≤ 5 / 8 := by
      have hp := mul_le_mul_of_nonneg_right hb₀ g.L_pos.le
      nlinarith
    have hroot := g.relation
    change g.b * (g.L + g.b) = 3 / 4 at hroot
    nlinarith [g.b_pos]
  have hm₀ : 6 * g.h + 9 ≤ m := by nlinarith [hr, sq_abs r, abs_nonneg r, g.h_nonneg]
  have hmpos : 0 < m := by linarith [g.h_nonneg]
  have hm : g.L * (g.L + 1) ≤ m := by
    dsimp [L]
    nlinarith [g.h_nonneg]
  have hp : 1 / 4 ≤ 1 - g.p := by linarith [g.p_le_three_quarters]
  have hsmallp : g.L ≤ 4 * (1 - g.p) := by
    have hprod := mul_nonneg g.h_nonneg (sub_nonneg.mpr ha)
    nlinarith [g.small_L_numerator, g.L_pos]
  have hN : 5 / 4 ≤ (1 - g.p) * m - g.L * g.H := by
    have h₀ := mul_le_mul_of_nonneg_right hsmallp g.H_pos.le
    have h₁ := mul_le_mul_of_nonneg_left
      (show 4 * g.H + 5 ≤ m by dsimp [H]; linarith [g.h_nonneg]) (by linarith : 0 ≤ 1 - g.p)
    nlinarith
  have hhL : g.h * g.L ≤ 2 * (g.b * m) := by
    have h := mul_le_mul_of_nonneg_right hb hmpos.le
    dsimp [L] at hm ⊢
    nlinarith [g.h_nonneg]
  have hβ : g.L * g.beta = g.a * g.b := by
    rw [beta, mul_div_cancel₀ _ g.L_pos.ne']
  have hCbound : g.a * g.h + g.beta * m ≤ 3 * (g.beta * m) := by
    have h := mul_le_mul_of_nonneg_left hhL g.a_pos.le
    have heq := congrArg (fun z => z * m) hβ
    have hA : g.a * g.h ≤ 2 * (g.beta * m) := by
      apply (mul_le_mul_iff_right₀ g.L_pos).mp
      nlinarith
    linarith
  have hdet : (1 / 100) * (g.a * g.h + g.beta * m) ≤
      (g.a * g.h + (1 - g.p) * m) * (g.a * g.h + g.beta * m) - (g.a * r) ^ 2 := by
    rw [g.coefficient_determinant_factored r m hr]
    have h := mul_le_mul_of_nonneg_left
      (show 3 / 100 ≤ (1 - g.p) * m - g.L * g.H by linarith) (mul_pos g.beta_pos hmpos).le
    nlinarith
  apply shifted_two_by_two_posSemidef _ _ _ _ ?_ hdet
  exact add_pos_of_nonneg_of_pos (mul_nonneg g.a_pos.le g.h_nonneg) (mul_pos g.beta_pos hmpos)

/-- Transfer any shifted coefficient estimate to the full F-weighted quadratic kernel. -/
theorem quadratic_gain_of_coefficient {ι : Type*} [Finite ι] (r m : ℝ)
    (hc : (!![g.a * g.h + (1 - g.p) * m - 1 / 100, g.a * r;
       g.a * r, g.a * g.h + g.beta * m] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) := by
  have hp := (quadratic_kernel_of_posSemidef hc u).hadamard (g.kernelF_posSemidef u hu).1
  have heq : (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) =
      (fun i j => g.a * g.h + (1 - g.p) * m - 1 / 100 +
        (g.a * r) * (u i + u j) + (g.a * g.h + g.beta * m) * u i * u j) ⊙
          (fun i j => g.kernelF (u i) (u j)) := by
    ext i j
    change _ = (g.a * g.h + (1 - g.p) * m - 1 / 100 +
      (g.a * r) * (u i + u j) + (g.a * g.h + g.beta * m) * u i * u j) * g.kernelF (u i) (u j)
    ring
  rw [heq]
  exact hp

end GroupParameters
end Proof
