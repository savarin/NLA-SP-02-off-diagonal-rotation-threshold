module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.KernelPositivity
public import Proof.LaplaceLowerBound
public import Proof.GramMultiplier
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# The multiplier energy inequalities for the actual F kernel, Section 3

The coefficient-form route is written in `../gram-route.md`. Positivity is used at the
matrix level and then evaluated on arbitrary real coefficient lists.
-/

@[expose] public section

namespace Proof

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The quadratic form of a real kernel. -/
def gramForm (M : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ := a ⬝ᵥ (M *ᵥ a)

/-- A diagonal multiplier on a coefficient list. -/
def coeffMul (u a : ι → ℝ) : ι → ℝ := fun i => u i * a i

/-- Diagonal multiplication of both rows and columns. -/
def diagKernel (u : ι → ℝ) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => u i * M i j * u j

theorem gramForm_nonneg (M : Matrix ι ι ℝ) (hM : M.PosSemidef) (a : ι → ℝ) :
    0 ≤ gramForm M a := by
  simpa [gramForm] using hM.dotProduct_mulVec_nonneg a

theorem gramForm_sub (M N : Matrix ι ι ℝ) (a : ι → ℝ) :
    gramForm (M - N) a = gramForm M a - gramForm N a := by
  simp [gramForm, sub_mulVec, dotProduct_sub]

theorem gramForm_smul (r : ℝ) (M : Matrix ι ι ℝ) (a : ι → ℝ) :
    gramForm (r • M) a = r * gramForm M a := by
  simp only [gramForm, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change a i * ((r * M i j) * a j) = r * (a i * (M i j * a j))
  ring

theorem gramForm_diagKernel (u a : ι → ℝ) (M : Matrix ι ι ℝ) :
    gramForm (diagKernel u M) a = gramForm M (coeffMul u a) := by
  simp only [gramForm, dotProduct, mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [diagKernel, coeffMul]
  ring

namespace GroupParameters

omit [Fintype ι] in
/-- The positive energy kernel from `pF=1+βuwF+gF` and the Laplace rank-one bound. -/
theorem multiplier_energy_posSemidef [Finite ι] (g : GroupParameters) (c : ℝ)
    (hc : 1 < 2 * g.t * (c ^ 2 - 1)) (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
    let v : ι → ℝ := fun i => 1 / (c ^ 2 - u i ^ 2)
    let ρ := g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2
    (g.p • F - g.beta • diagKernel u F - ρ • diagKernel v F).PosSemidef := by
  dsimp only
  let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
  let v : ι → ℝ := fun i => 1 / (c ^ 2 - u i ^ 2)
  let ρ := g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2
  let L : Matrix ι ι ℝ := fun i j => g.kernelG (u i) (u j) -
    ρ / ((c ^ 2 - u i ^ 2) * (c ^ 2 - u j ^ 2))
  let O : Matrix ι ι ℝ := fun _ _ => 1
  have hL : L.PosSemidef := g.kernelG_rank_one_lower c hc u hu
  have hp := (constant_kernel_posSemidef (ι := ι) 1 zero_le_one).add
    (hL.hadamard (g.kernelF_posSemidef u hu).1)
  have heq : g.p • F - g.beta • diagKernel u F - ρ • diagKernel v F = O + L ⊙ F := by
    ext i j
    have hi := g.kernelF_inverse (hu i) (hu j)
    dsimp only [kernelPhi] at hi
    change g.p * g.kernelF (u i) (u j) -
      g.beta * (u i * g.kernelF (u i) (u j) * u j) -
        ρ * (v i * g.kernelF (u i) (u j) * v j) =
      1 + (g.kernelG (u i) (u j) -
        ρ / ((c ^ 2 - u i ^ 2) * (c ^ 2 - u j ^ 2))) * g.kernelF (u i) (u j)
    dsimp [v]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    linear_combination hi
  change (g.p • F - g.beta • diagKernel u F - ρ • diagKernel v F).PosSemidef
  rw [heq]
  exact hp

/-- Both energy estimates used in the manuscript, evaluated on any coefficient list. -/
theorem multiplier_energy_inequalities (g : GroupParameters) (c : ℝ)
    (hc : 1 < 2 * g.t * (c ^ 2 - 1)) (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
    let v : ι → ℝ := fun i => 1 / (c ^ 2 - u i ^ 2)
    let ρ := g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2
    (∀ a, ρ * gramForm F (coeffMul v a) ≤
      g.p * gramForm F a - g.beta * gramForm F (coeffMul u a)) ∧
    (∀ a, ρ * gramForm F (coeffMul v (coeffMul u a)) ≤ g.p * gramForm F (coeffMul u a)) := by
  dsimp only
  let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
  let v : ι → ℝ := fun i => 1 / (c ^ 2 - u i ^ 2)
  let ρ := g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2
  have hE := g.multiplier_energy_posSemidef c hc u hu
  change (g.p • F - g.beta • diagKernel u F - ρ • diagKernel v F).PosSemidef at hE
  have h₀ (a : ι → ℝ) : ρ * gramForm F (coeffMul v a) ≤
      g.p * gramForm F a - g.beta * gramForm F (coeffMul u a) := by
    have h := gramForm_nonneg _ hE a
    rw [gramForm_sub, gramForm_sub, gramForm_smul, gramForm_smul, gramForm_smul,
      gramForm_diagKernel, gramForm_diagKernel] at h
    linarith
  refine ⟨h₀, ?_⟩
  intro a
  have h := h₀ (coeffMul u a)
  have hp := mul_nonneg g.beta_pos.le (gramForm_nonneg F (g.kernelF_posSemidef u hu).1
    (coeffMul u (coeffMul u a)))
  linarith

/-- The inverse multiplier estimate on Gram sums, without a quotient-space construction. -/
theorem kernel_inverse_multiplier_bound (g : GroupParameters) (c : ℝ) (hc₀ : 1 < |c|)
    (hc : 1 < 2 * g.t * (c ^ 2 - 1)) (u : ι → ℝ) (hu : ∀ i, |u i| < 1) (a : ι → ℝ) :
    let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
    let ρ := g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2
    ρ * gramForm F a ≤ g.p * (c ^ 2 + g.p / g.beta) *
      gramForm F (coeffMul (fun i => c + u i) a) := by
  classical
  dsimp only
  let F : Matrix ι ι ℝ := fun i j => g.kernelF (u i) (u j)
  let v : ι → ℝ := fun i => 1 / (c ^ 2 - u i ^ 2)
  let ρ := g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2
  let B := Matrix.toBilin' F
  let U := coeffMul u
  let J := coeffMul v
  let f := coeffMul (fun i => c + u i) a
  have hρ : 0 < ρ := by
    exact div_pos (mul_pos g.b_pos (sub_pos.mpr hc)) (pow_pos g.t_pos 2)
  have hB (z : ι → ℝ) : 0 ≤ B z z := by
    change 0 ≤ Matrix.toBilin' F z z
    rw [Matrix.toBilin'_apply']
    exact gramForm_nonneg F (g.kernelF_posSemidef u hu).1 z
  have hEnergy := g.multiplier_energy_inequalities c hc u hu
  have h₀ (z : ι → ℝ) : ρ * B (J z) (J z) ≤ g.p * B z z - g.beta * B (U z) (U z) := by
    simpa only [B, U, J, Matrix.toBilin'_apply', gramForm] using hEnergy.1 z
  have h₁ (z : ι → ℝ) : ρ * B (J (U z)) (J (U z)) ≤ g.p * B (U z) (U z) := by
    simpa only [B, U, J, Matrix.toBilin'_apply', gramForm] using hEnergy.2 z
  have h := gram_multiplier_bound B hB g.p g.beta ρ c g.p_pos g.beta_pos hρ U J h₀ h₁ f
  have hid : c • J f - J (U f) = a := by
    funext i
    have hden : c ^ 2 - u i ^ 2 ≠ 0 := by
      have hu₂ := one_sub_sq_pos (hu i)
      nlinarith [sq_abs c, abs_nonneg c]
    dsimp [J, U, f, coeffMul, v]
    field_simp [hden]; ring
  rw [hid] at h
  simpa only [B, f, Matrix.toBilin'_apply', gramForm] using h

end GroupParameters
end Proof
