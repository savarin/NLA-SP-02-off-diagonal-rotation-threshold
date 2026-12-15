module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# One-group parameters, Sections 2–3

The canonical positive root exists for every nonnegative half-width. The identities here
are the scalar algebra used in the kernel inequality, not the kernel positivity theorem.
-/

@[expose] public section

namespace Proof

/-- The relation (par), with the normalized gap equal to one. -/
structure GroupParameters where
  h : ℝ
  b : ℝ
  h_nonneg : 0 ≤ h
  b_pos : 0 < b
  relation : b * (2 * h + 1 + b) = 3 / 4

namespace GroupParameters

/-- The positive root of `b(L+b)=3/4`; thus the parameter structure is inhabited for every hull. -/
noncomputable def ofHalfWidth (h : ℝ) (hh : 0 ≤ h) : GroupParameters where
  h := h
  b := (Real.sqrt ((2 * h + 1) ^ 2 + 3) - (2 * h + 1)) / 2
  h_nonneg := hh
  b_pos := by
    have hL : 0 < 2 * h + 1 := by linarith
    have hs := Real.sq_sqrt (show 0 ≤ (2 * h + 1) ^ 2 + 3 by positivity)
    have hn := Real.sqrt_nonneg ((2 * h + 1) ^ 2 + 3)
    nlinarith
  relation := by
    have hs := Real.sq_sqrt (show 0 ≤ (2 * h + 1) ^ 2 + 3 by positivity)
    nlinarith

variable (g : GroupParameters)

def H : ℝ := g.h + 1
def L : ℝ := 2 * g.h + 1
def a : ℝ := g.h + g.b
noncomputable def beta : ℝ := g.a * g.b / g.L
noncomputable def p : ℝ := g.b + g.beta
noncomputable def t : ℝ := g.a ^ 2 * g.b / (2 * (3 / 4))

theorem H_pos : 0 < g.H := by dsimp [H]; linarith [g.h_nonneg]
theorem L_pos : 0 < g.L := by dsimp [L]; linarith [g.h_nonneg]
theorem a_pos : 0 < g.a := by dsimp [a]; linarith [g.h_nonneg, g.b_pos]

theorem b_le_half : g.b ≤ 1 / 2 := by
  have hb := g.relation
  have hhb := mul_nonneg g.h_nonneg g.b_pos.le
  nlinarith [g.b_pos]

theorem a_le_half_L : g.a ≤ g.L / 2 := by
  dsimp [a, L]
  linarith [g.b_le_half]

theorem beta_pos : 0 < g.beta := by
  exact div_pos (mul_pos g.a_pos g.b_pos) g.L_pos

theorem p_pos : 0 < g.p := by
  dsimp [p]
  linarith [g.b_pos, g.beta_pos]

theorem beta_le_half_b : g.beta ≤ g.b / 2 := by
  rw [beta, div_le_iff₀ g.L_pos]
  have h := mul_le_mul_of_nonneg_right g.a_le_half_L g.b_pos.le
  nlinarith

theorem p_le_three_halves_b : g.p ≤ 3 * g.b / 2 := by
  dsimp [p]
  linarith [g.beta_le_half_b]

theorem p_le_three_quarters : g.p ≤ 3 / 4 := by
  linarith [g.p_le_three_halves_b, g.b_le_half]

theorem H_mul_b_le : g.H * g.b ≤ 3 / 4 := by
  have hb := g.relation
  have hh := mul_nonneg g.h_nonneg g.b_pos.le
  dsimp [H]
  nlinarith [sq_nonneg g.b]

theorem p_le_nine_eighths_div_H : g.p ≤ 9 / (8 * g.H) := by
  rw [le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) g.H_pos)]
  have h := mul_le_mul_of_nonneg_left g.p_le_three_halves_b g.H_pos.le
  nlinarith [g.H_mul_b_le]

theorem H_sub_a : g.H - g.a = 1 - g.b := by dsimp [H, a]; ring

theorem H_sub_a_ge_half : 1 / 2 ≤ g.H - g.a := by
  rw [g.H_sub_a]
  linarith [g.b_le_half]

theorem H_sq_sub_a_sq : g.H ^ 2 - g.a ^ 2 = (1 - g.b) * (g.L + g.b) := by
  dsimp [H, a, L]
  ring

theorem g_denominator : g.H ^ 2 + 3 / 4 - g.a ^ 2 = g.L + g.b := by
  dsimp [H, a, L]
  nlinarith [g.relation]

theorem kernel_numerator : g.h ^ 2 - 3 / 4 + g.L * g.p = g.a * g.h := by
  dsimp [p, beta]
  rw [mul_add, mul_div_cancel₀ _ g.L_pos.ne']
  dsimp [a, L]
  nlinarith [g.relation]

theorem kernel_cross : g.a ^ 2 - g.L * g.beta = g.a * g.h := by
  dsimp [beta]
  rw [mul_div_cancel₀ _ g.L_pos.ne']
  dsimp [a]
  ring

theorem L_sq : g.L ^ 2 = 4 * g.a * (g.a + 1) - 2 := by
  dsimp [L, a]
  nlinarith [g.relation]

theorem small_L_numerator : g.L * (4 * (1 - g.p) - g.L) =
    4 * g.h * (1 - g.a) := by
  have hk := g.kernel_numerator
  dsimp only [L, a] at hk ⊢
  nlinarith [hk]

/-- Equation (det); `m` is later instantiated by `r²−h²`. -/
theorem coefficient_determinant (m : ℝ) :
    (g.a * g.h + (1 - g.p) * m) * (g.a * g.h + g.beta * m) -
      g.a ^ 2 * (g.h ^ 2 + m) =
        m * ((1 - g.p) * g.beta * m - g.a * g.b * g.H) := by
  dsimp [p, beta, a, L, H]
  field_simp
  ring

end GroupParameters
end Proof
