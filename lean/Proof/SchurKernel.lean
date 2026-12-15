module

public import Proof.SpectralMultiplier
import Mathlib.Tactic

set_option linter.style.header false

/-! The signed quadratic-form zero-kernel step in the directional Schur test. -/

@[expose] public section

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Positive and negative diagonal compressions of a Hermitian form give zero kernel. -/
theorem signed_schur_kernel_zero (S : E →ₗ[ℂ] E) (hS : S.IsSymmetric)
    (x y : E) (hker : S (x + y) = 0) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hpos : a * ‖x‖ ^ 2 ≤ (inner ℂ x (S x)).re)
    (hneg : (inner ℂ y (S y)).re ≤ -b * ‖y‖ ^ 2) : x = 0 ∧ y = 0 := by
  have hx := congrArg (fun w => (inner ℂ x w).re) hker
  have hy := congrArg (fun w => (inner ℂ y w).re) hker
  simp only [map_add, inner_add_right, Complex.add_re, inner_zero_right, Complex.zero_re] at hx hy
  have hcross : (inner ℂ x (S y)).re = (inner ℂ y (S x)).re := by
    rw [← hS x y, ← inner_conj_symm y (S x), Complex.conj_re]
  have hzero : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 ≤ 0 := by linarith
  have hx0 : ‖x‖ = 0 := by
    have hp := mul_nonneg hb.le (sq_nonneg ‖y‖)
    have hle : a * ‖x‖ ^ 2 ≤ a * 0 := by linarith
    have hsq := (mul_le_mul_iff_right₀ ha).mp hle
    nlinarith [norm_nonneg x]
  have hy0 : ‖y‖ = 0 := by
    have hp := mul_nonneg ha.le (sq_nonneg ‖x‖)
    have hle : b * ‖y‖ ^ 2 ≤ b * 0 := by linarith
    have hsq := (mul_le_mul_iff_right₀ hb).mp hle
    nlinarith [norm_nonneg y]
  exact ⟨norm_eq_zero.mp hx0, norm_eq_zero.mp hy0⟩

end Proof
