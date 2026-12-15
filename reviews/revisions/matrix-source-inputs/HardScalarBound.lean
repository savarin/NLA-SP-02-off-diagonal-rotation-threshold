module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.KernelScalarBounds
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# The hard-range scalar bound D(m) ≥ 4L/25, Section 3

This is the exact scalar estimate used after the multiplier norm bound. The latter is not
assumed to be proved by this file, and the hard exterior kernel inequality remains open.
-/

@[expose] public section

namespace Proof.GroupParameters

variable (g : GroupParameters)

def W : ℝ := g.L + g.b
noncomputable def j : ℝ := 1 + g.a / g.L
def K : ℝ := g.h ^ 2 + g.a ^ 2 + g.a * g.L
noncomputable def hardD (m : ℝ) : ℝ :=
  16 * (m - g.L - 3 / 4) - 3 * g.j * (g.j * m - g.h) * (m + g.K) / g.W ^ 2

theorem W_pos : 0 < g.W := by dsimp [W]; linarith [g.L_pos, g.b_pos]
theorem j_ge_one : 1 ≤ g.j := by
  have h := div_pos g.a_pos g.L_pos
  dsimp [j]
  linarith
theorem j_pos : 0 < g.j := by linarith [g.j_ge_one]
theorem K_nonneg : 0 ≤ g.K := by
  dsimp [K]
  positivity [g.a_pos, g.L_pos]

theorem W_sq : g.W ^ 2 = g.L ^ 2 + 3 / 2 - g.b ^ 2 := by
  dsimp [W, L]
  nlinarith [g.relation]

theorem K_eq : g.K = g.W ^ 2 - 3 * g.L / 2 + 1 / 2 - g.b := by
  dsimp [K, W, a, L]
  nlinarith [g.relation]

theorem b_lt_three_tenths (hlarge : 6 ≤ g.L ^ 2) : g.b < 3 / 10 := by
  have hL : 12 / 5 < g.L := by nlinarith [g.L_pos]
  by_contra hb
  have hb₀ : 0 ≤ g.b - 3 / 10 := by linarith
  have hp := mul_nonneg hb₀ (show 0 ≤ g.L - 12 / 5 by linarith)
  have hroot := g.relation
  change g.b * (g.L + g.b) = 3 / 4 at hroot
  nlinarith [sq_nonneg (g.b - 3 / 10)]

theorem W_sq_lower (hlarge : 6 ≤ g.L ^ 2) : g.L ^ 2 + 7 / 5 ≤ g.W ^ 2 := by
  rw [g.W_sq]
  nlinarith [g.b_lt_three_tenths hlarge, g.b_pos]

theorem j_le_hardJ (hlarge : 6 ≤ g.L ^ 2) : g.j ≤ Proof.hardJ g.L := by
  have ha : g.a ≤ g.L / 2 - 1 / 5 := by
    have hb := g.b_lt_three_tenths hlarge
    dsimp [a, L]
    linarith
  calc g.j = 1 + g.a / g.L := rfl
    _ ≤ 1 + (g.L / 2 - 1 / 5) / g.L :=
      by linarith [div_le_div_of_nonneg_right ha g.L_pos.le]
    _ = Proof.hardJ g.L := by
      unfold Proof.hardJ
      field_simp [g.L_pos.ne']
      ring

/-- Comparison with the explicit concave quadratic used for the endpoint check. -/
theorem hardD_ge_hardD0 (m : ℝ) (hlarge : 6 ≤ g.L ^ 2) (hm : 2 * g.L + 2 ≤ m) :
    Proof.hardD0 g.L m ≤ g.hardD m := by
  let N := m - 3 * g.L / 2 + 1 / 2
  let D := g.L ^ 2 + 7 / 5
  let J := Proof.hardJ g.L
  have hm₀ : 0 ≤ m := by linarith [g.L_pos]
  have hmh : g.h ≤ m := by dsimp [L] at hm; linarith [g.h_nonneg]
  have hN : 0 ≤ N := by dsimp [N]; linarith [g.L_pos]
  have hD : 0 < D := by dsimp [D]; positivity
  have hW : D ≤ g.W ^ 2 := g.W_sq_lower hlarge
  have hWpos : 0 < g.W ^ 2 := pow_pos g.W_pos 2
  have hj : g.j ≤ J := g.j_le_hardJ hlarge
  have hJ : 0 ≤ J := g.j_pos.le.trans hj
  have hjm : 0 ≤ g.j * m - g.h := by nlinarith [g.j_ge_one]
  have hJm : 0 ≤ J * m - g.h := by
    have h := mul_le_mul_of_nonneg_right hj hm₀
    linarith
  have hratio : (m + g.K) / g.W ^ 2 ≤ 1 + N / D := by
    have htop : m + g.K ≤ g.W ^ 2 + N := by rw [g.K_eq]; dsimp [N]; linarith [g.b_pos]
    calc (m + g.K) / g.W ^ 2 ≤ (g.W ^ 2 + N) / g.W ^ 2 :=
        div_le_div_of_nonneg_right htop hWpos.le
      _ = 1 + N / g.W ^ 2 := by field_simp [g.W_pos.ne']
      _ ≤ 1 + N / D := by
        linarith [div_le_div_of_nonneg_left hN hD hW]
  have hratio₀ : 0 ≤ (m + g.K) / g.W ^ 2 := div_nonneg (add_nonneg hm₀ g.K_nonneg) hWpos.le
  have hprod : g.j * (g.j * m - g.h) ≤ J * (J * m - g.h) := by
    apply mul_le_mul hj
    · exact sub_le_sub_right (mul_le_mul_of_nonneg_right hj hm₀) g.h
    · exact hjm
    · exact hJ
  have hbound := mul_le_mul hprod hratio hratio₀ (mul_nonneg hJ hJm)
  have hh : g.h = (g.L - 1) / 2 := by dsimp [L]; ring
  dsimp only [hardD, Proof.hardD0]
  rw [← hh]
  change 16 * (m - g.L - 3 / 4) - 3 * J * (J * m - g.h) * (1 + N / D) ≤ _
  have heq : 3 * g.j * (g.j * m - g.h) * (m + g.K) / g.W ^ 2 =
      3 * (g.j * (g.j * m - g.h) * ((m + g.K) / g.W ^ 2)) := by ring
  rw [heq]
  nlinarith [hbound]

/-- The scalar conclusion used in the full hard exterior multiplier argument. -/
theorem hardD_lower (m : ℝ) (hlarge : 6 ≤ g.L ^ 2)
    (hm₀ : 2 * g.L + 2 ≤ m) (hm₁ : m ≤ g.L ^ 2 + g.L) :
    4 * g.L / 25 ≤ g.hardD m := by
  exact (Proof.hardD0_lower g.L m g.L_pos hlarge hm₀ hm₁).trans
    (g.hardD_ge_hardD0 m hlarge hm₀)

end Proof.GroupParameters
