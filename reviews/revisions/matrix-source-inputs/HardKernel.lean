module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.GramEnergy
public import Proof.HardRangeConstants
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-! The intermediate exterior kernel inequality, including the strict gain, Section 3. -/

@[expose] public section

namespace Proof

open Matrix

variable {ι : Type*} [Fintype ι]

theorem gramForm_add (M N : Matrix ι ι ℝ) (a : ι → ℝ) :
    gramForm (M + N) a = gramForm M a + gramForm N a := by
  simp [gramForm, add_mulVec, dotProduct_add]

namespace GroupParameters

omit [Fintype ι] in
/-- The full quadratic coefficient kernel has the source's gain in the hard exterior range. -/
theorem hard_quadratic_kernel_gain [Finite ι] (g : GroupParameters) (r m : ℝ) (hr : g.a < |r|)
    (hr₂ : r ^ 2 = g.h ^ 2 + m) (hlarge : 6 ≤ g.L ^ 2)
    (hm₀ : 2 * g.L + 2 ≤ m) (hm₁ : m ≤ g.L ^ 2 + g.L)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) := by
  classical
  let := Fintype.ofFinite ι
  let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
  let c := r / g.a
  let ρ := g.multiplierRho c
  let D := g.p * (c ^ 2 + g.p / g.beta)
  let P := diagKernel (fun i => c + u i) F
  let U := diagKernel u F
  let χ := g.a * g.h + g.beta * m - g.a ^ 2
  let Q := g.a ^ 2 • P + (g.h * g.b - g.p * m - 1 / 100) • F + χ • U
  have hF : F.PosSemidef := (g.kernelF_posSemidef u hu).1
  have hdiag (v : ι → ℝ) : (diagKernel v F).PosSemidef := by
    have heq : diagKernel v F = vecMulVec v (star v) ⊙ F := by
      ext i j
      simp [diagKernel, vecMulVec, hadamard_apply]
      ring
    rw [heq]
    exact (posSemidef_vecMulVec_self_star v).hadamard hF
  have hP : P.PosSemidef := hdiag _
  have hU : U.PosSemidef := hdiag _
  have hχ : 0 ≤ χ := by
    have hmL : g.L ≤ m := by linarith [g.L_pos]
    have h := mul_le_mul_of_nonneg_right hmL g.beta_pos.le
    dsimp [χ]
    nlinarith [g.kernel_cross]
  have hD : 0 < D := by dsimp [D]; positivity [g.p_pos, g.beta_pos]
  have hc₀ : 1 < |c| := by
    dsimp [c]
    rw [abs_div, abs_of_pos g.a_pos, lt_div_iff₀ g.a_pos, one_mul]
    exact hr
  have hc : 1 < 2 * g.t * (c ^ 2 - 1) := by
    have hpos : 0 < (m - g.L - 3 / 4) / g.W :=
      div_pos (by linarith [g.L_pos]) g.W_pos
    have heq := g.multiplier_decay_identity r m hr₂
    change 2 * g.t * (c ^ 2 - 1) - 1 = _ at heq
    linarith
  have hcoef : 1 / 100 ≤ g.a ^ 2 * ρ / D + g.h * g.b - g.p * m :=
    g.hard_coefficient_lower r m hr₂ hlarge hm₀ hm₁
  have hQ : Q.PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact ((hP.isHermitian.smul (by simp [IsSelfAdjoint])).add
        (hF.isHermitian.smul (by simp [IsSelfAdjoint]))).add
        (hU.isHermitian.smul (by simp [IsSelfAdjoint]))
    · intro a
      change 0 ≤ gramForm Q a
      have hInv' := g.kernel_inverse_multiplier_bound c hc₀ hc u hu a
      change ρ * gramForm F a ≤ D * gramForm F (coeffMul (fun i => c + u i) a) at hInv'
      rw [← gramForm_diagKernel] at hInv'
      change ρ * gramForm F a ≤ D * gramForm P a at hInv'
      have hmult : (g.a ^ 2 * ρ / D) * gramForm F a ≤ g.a ^ 2 * gramForm P a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hD]
        have h := mul_le_mul_of_nonneg_left hInv' (sq_nonneg g.a)
        nlinarith
      have hC := mul_nonneg (sub_nonneg.mpr hcoef) (gramForm_nonneg F hF a)
      have hrest := mul_nonneg hχ (gramForm_nonneg U hU a)
      dsimp only [Q]
      rw [gramForm_add, gramForm_add, gramForm_smul, gramForm_smul, gramForm_smul]
      nlinarith
  have hconst : g.a * g.h + (1 - g.p) * m = r ^ 2 + g.h * g.b - g.p * m := by
    rw [hr₂]
    dsimp [a]
    ring
  have heq : (fun i j =>
      (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
      Matrix ι ι ℝ) = Q := by
    ext i j
    change _ = g.a ^ 2 * ((c + u i) * g.kernelF (u i) (u j) * (c + u j)) +
      (g.h * g.b - g.p * m - 1 / 100) * g.kernelF (u i) (u j) +
      χ * (u i * g.kernelF (u i) (u j) * u j)
    rw [hconst]
    dsimp [c, χ]
    field_simp [g.a_pos.ne']; ring
  rw [heq]
  exact hQ

omit [Fintype ι] in
/-- Lemma 3 with gain F/100 in the intermediate exterior range. -/
theorem kernel_inequality_hard [Finite ι] (g : GroupParameters) (r m : ℝ)
    (hr : g.a < |r|) (hr₂ : r ^ 2 = g.h ^ 2 + m) (hlarge : 6 ≤ g.L ^ 2)
    (hm₀ : 2 * g.L + 2 ≤ m) (hm₁ : m ≤ g.L ^ 2 + g.L)
    (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) -
          (1 / 100) * g.kernelF (u i) (u j) : Matrix ι ι ℝ) := by
  have hp := g.hard_quadratic_kernel_gain r m hr hr₂ hlarge hm₀ hm₁ u hu
  have heq : (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) -
          (1 / 100) * g.kernelF (u i) (u j) : Matrix ι ι ℝ) =
      (fun i j => (g.a * g.h + (1 - g.p) * m + g.a * r * (u i + u j) +
        (g.a * g.h + g.beta * m) * u i * u j - 1 / 100) * g.kernelF (u i) (u j) :
        Matrix ι ι ℝ) := by
    ext i j
    rw [g.kernel_residual_eq_quadratic r (hu i) (hu j)]
    rw [show r ^ 2 - g.h ^ 2 = m by linarith [hr₂]]
    ring
  rw [heq]
  exact hp

end GroupParameters
end Proof
