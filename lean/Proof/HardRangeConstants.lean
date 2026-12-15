module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.HardScalarBound
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# The coefficient after the hard-range multiplier estimate, Section 3

The exact bridge from the inverse Gram multiplier bound to the scalar D(m) estimate.
This file does not yet assemble the full exterior kernel inequality.
-/

@[expose] public section

namespace Proof.GroupParameters

variable (g : GroupParameters)

noncomputable def multiplierRho (c : ℝ) : ℝ :=
  g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2

theorem b_as_W : g.b = 3 / (4 * g.W) := by
  apply (eq_div_iff (mul_pos (by norm_num : (0 : ℝ) < 4) g.W_pos).ne').mpr
  have h := g.relation
  change g.b * g.W = 3 / 4 at h
  nlinarith

theorem t_as_W : g.t = g.a ^ 2 / (2 * g.W) := by
  unfold t
  rw [g.b_as_W]
  field_simp [g.W_pos.ne']

theorem p_as_bj : g.p = g.b * g.j := by
  dsimp [p, beta, j]
  field_simp [g.L_pos.ne']

theorem a_sq_sub_h_sq : g.a ^ 2 - g.h ^ 2 = 3 / 4 - g.b := by
  dsimp [a]
  nlinarith [g.relation]

theorem multiplier_decay_identity (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m) :
    2 * g.t * ((r / g.a) ^ 2 - 1) - 1 = (m - g.L - 3 / 4) / g.W := by
  calc
    2 * g.t * ((r / g.a) ^ 2 - 1) - 1 = (r ^ 2 - g.a ^ 2 - g.W) / g.W := by
      rw [g.t_as_W]
      field_simp [g.a_pos.ne', g.W_pos.ne']
    _ = (m - g.L - 3 / 4) / g.W := by
      congr 1
      rw [hr]
      dsimp [W]
      linarith [g.a_sq_sub_h_sq]

theorem multiplier_sum_identity (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m) :
    (r / g.a) ^ 2 + g.p / g.beta = (m + g.K) / g.a ^ 2 := by
  rw [div_pow, hr]
  dsimp [p, beta, K]
  field_simp [g.a_pos.ne', g.b_pos.ne', g.L_pos.ne'] ; ring

theorem multiplier_coefficient_identity (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m)
    (hmK : 0 < m + g.K) :
    g.a ^ 2 * g.multiplierRho (r / g.a) /
      (g.p * ((r / g.a) ^ 2 + g.p / g.beta)) =
      4 * g.W * (m - g.L - 3 / 4) / (g.j * (m + g.K)) := by
  unfold multiplierRho
  rw [g.multiplier_decay_identity r m hr, g.multiplier_sum_identity r m hr,
    g.t_as_W, g.p_as_bj]
  field_simp [g.a_pos.ne', g.b_pos.ne', g.W_pos.ne', g.j_pos.ne', hmK.ne'] ; ring

/-- The displayed coefficient immediately before the definition of D(m). -/
theorem hard_coefficient_identity (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m)
    (hmK : 0 < m + g.K) :
    g.a ^ 2 * g.multiplierRho (r / g.a) /
        (g.p * ((r / g.a) ^ 2 + g.p / g.beta)) + g.h * g.b - g.p * m =
      g.W * g.hardD m / (4 * g.j * (m + g.K)) := by
  rw [g.multiplier_coefficient_identity r m hr hmK, g.p_as_bj, g.b_as_W]
  unfold hardD
  field_simp [g.W_pos.ne', g.j_pos.ne', hmK.ne'] ; ring

theorem j_le_three_halves : g.j ≤ 3 / 2 := by
  have ha : g.a / g.L ≤ 1 / 2 := (div_le_iff₀ g.L_pos).mpr (by linarith [g.a_le_half_L])
  dsimp [j]
  linarith

theorem K_le_L_sq : g.K ≤ g.L ^ 2 := by
  have hh : g.h ≤ g.L / 2 := by dsimp [L]; linarith
  have hh₂ : g.h ^ 2 ≤ g.L ^ 2 / 4 := by nlinarith [g.h_nonneg, g.L_pos]
  have ha₂ : g.a ^ 2 ≤ g.L ^ 2 / 4 := by nlinarith [g.a_pos, g.a_le_half_L, g.L_pos]
  have haL := mul_le_mul_of_nonneg_right g.a_le_half_L g.L_pos.le
  dsimp [K]
  nlinarith

/-- The hard-range coefficient is at least 1/100, as needed for the strict gain. -/
theorem hard_coefficient_lower (r m : ℝ) (hr : r ^ 2 = g.h ^ 2 + m)
    (hlarge : 6 ≤ g.L ^ 2) (hm₀ : 2 * g.L + 2 ≤ m) (hm₁ : m ≤ g.L ^ 2 + g.L) :
    1 / 100 ≤ g.a ^ 2 * g.multiplierRho (r / g.a) /
        (g.p * ((r / g.a) ^ 2 + g.p / g.beta)) + g.h * g.b - g.p * m := by
  have hm : 0 < m := by linarith [g.L_pos]
  have hmK : 0 < m + g.K := add_pos_of_pos_of_nonneg hm g.K_nonneg
  rw [g.hard_coefficient_identity r m hr hmK]
  have hden : 0 < 4 * g.j * (m + g.K) := by positivity [g.j_pos]
  rw [le_div_iff₀ hden]
  have hD := g.hardD_lower m hlarge hm₀ hm₁
  have hW : g.L ≤ g.W := by dsimp [W]; linarith [g.b_pos]
  have hnum : 4 * g.L ^ 2 / 25 ≤ g.W * g.hardD m := by
    have h := mul_le_mul hW hD (show 0 ≤ 4 * g.L / 25 by positivity [g.L_pos]) g.W_pos.le
    nlinarith
  have hL₂ : 2 ≤ g.L := by nlinarith [g.L_pos]
  have hmKbound : m + g.K ≤ 5 * g.L ^ 2 / 2 := by
    have h := mul_nonneg g.L_pos.le (sub_nonneg.mpr hL₂)
    nlinarith [g.K_le_L_sq]
  have hdenbound : 4 * g.j * (m + g.K) ≤ 15 * g.L ^ 2 := by
    have h := mul_le_mul g.j_le_three_halves hmKbound hmK.le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    nlinarith
  nlinarith [pow_pos g.L_pos 2]

end Proof.GroupParameters
