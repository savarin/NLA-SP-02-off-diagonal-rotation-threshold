module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Multiplier estimate on coefficient Gram forms, Section 3

The same weighted argument works for a possibly degenerate Gram form. This avoids choosing
a quotient Hilbert space during the remaining finite kernel proof. Its two energy inputs
still have to be derived from F and the Laplace lower bound.
-/

@[expose] public section

namespace Proof

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Weighted Cauchy–Schwarz for a possibly degenerate positive bilinear form. -/
theorem gram_weighted_two_term (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ z, 0 ≤ B z z)
    (p β c : ℝ) (hp : 0 < p) (hβ : 0 < β) (x y : E) :
    B (c • x - y) (c • x - y) ≤
      (c ^ 2 + p / β) * (B x x + (β / p) * B y y) := by
  have hexpand (a b : ℝ) : B (a • x + b • y) (a • x + b • y) =
      a ^ 2 * B x x + a * b * (B x y + B y x) + b ^ 2 * B y y := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hminus : c • x - y = c • x + (-1 : ℝ) • y := by simp [sub_eq_add_neg]
  have heq : (p * β) * ((c ^ 2 + p / β) * (B x x + (β / p) * B y y) -
      B (c • x - y) (c • x - y)) = B (p • x + (c * β) • y) (p • x + (c * β) • y) := by
    rw [hminus, hexpand, hexpand]
    field_simp; ring
  have hpos : 0 ≤ (p * β) * ((c ^ 2 + p / β) * (B x x + (β / p) * B y y) -
      B (c • x - y) (c • x - y)) := by
    rw [heq]
    exact hB _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos (mul_pos hp hβ))

/-- The energy estimate before identifying the coordinate multiplier inverse. -/
theorem gram_multiplier_bound (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ z, 0 ≤ B z z)
    (p β ρ c : ℝ) (hp : 0 < p) (hβ : 0 < β) (hρ : 0 < ρ) (U J : E → E)
    (h₀ : ∀ f, ρ * B (J f) (J f) ≤ p * B f f - β * B (U f) (U f))
    (h₁ : ∀ f, ρ * B (J (U f)) (J (U f)) ≤ p * B (U f) (U f)) (f : E) :
    ρ * B (c • J f - J (U f)) (c • J f - J (U f)) ≤
      p * (c ^ 2 + p / β) * B f f := by
  have hcost : ρ * (B (J f) (J f) + (β / p) * B (J (U f)) (J (U f))) ≤ p * B f f := by
    have h := mul_le_mul_of_nonneg_left (h₁ f) (div_pos hβ hp).le
    have heq : (β / p) * (p * B (U f) (U f)) = β * B (U f) (U f) := by field_simp
    rw [heq] at h
    nlinarith [h₀ f]
  have hnorm := mul_le_mul_of_nonneg_left (gram_weighted_two_term B hB p β c hp hβ
    (J f) (J (U f))) hρ.le
  have hprod := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ c ^ 2 + p / β by positivity)
  nlinarith

end Proof
