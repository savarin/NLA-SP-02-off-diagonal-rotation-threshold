module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.CoefficientKernel
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Weighted two-term estimate in the multiplier argument, Section 3

This proves the norm bound from the two energy inequalities and the inverse decomposition.
The Gram construction of U and the Laplace lower bound producing these hypotheses remain open.
-/

@[expose] public section

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two-term weighted Cauchy–Schwarz estimate used for `cJ−JU`. -/
theorem weighted_two_term_norm (p β c : ℝ) (hp : 0 < p) (hβ : 0 < β) (hc : 0 ≤ c)
    (x y : E) :
    ‖c • x - y‖ ^ 2 ≤ (c ^ 2 + p / β) * (‖x‖ ^ 2 + (β / p) * ‖y‖ ^ 2) := by
  have hdet : (-c) ^ 2 ≤ (p / β) * (c ^ 2 * β / p) := by
    apply le_of_eq
    field_simp
  have hquad := quadratic_nonneg_of_det (div_pos hp hβ).le
    (div_nonneg (mul_nonneg (sq_nonneg c) hβ.le) hp.le) hdet ‖x‖ ‖y‖
  have htriangle : ‖c • x - y‖ ≤ c * ‖x‖ + ‖y‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] using norm_sub_le (c • x) y
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) htriangle 2
  have heq : (c ^ 2 + p / β) * (‖x‖ ^ 2 + (β / p) * ‖y‖ ^ 2) -
      (c * ‖x‖ + ‖y‖) ^ 2 =
      (p / β) * ‖x‖ ^ 2 + 2 * (-c) * ‖x‖ * ‖y‖ + (c ^ 2 * β / p) * ‖y‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- The pointwise multiplier bound, before substituting the formula for ρ. -/
theorem multiplier_pointwise_bound (p β ρ c : ℝ) (hp : 0 < p) (hβ : 0 < β)
    (hρ : 0 < ρ) (hc : 0 ≤ c) (U J : E →L[ℝ] E)
    (h₀ : ∀ f, ρ * ‖J f‖ ^ 2 ≤ p * ‖f‖ ^ 2 - β * ‖U f‖ ^ 2)
    (h₁ : ∀ f, ρ * ‖J (U f)‖ ^ 2 ≤ p * ‖U f‖ ^ 2) (f : E) :
    ρ * ‖c • J f - J (U f)‖ ^ 2 ≤ p * (c ^ 2 + p / β) * ‖f‖ ^ 2 := by
  have hcost : ρ * (‖J f‖ ^ 2 + (β / p) * ‖J (U f)‖ ^ 2) ≤ p * ‖f‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (h₁ f) (div_pos hβ hp).le
    have heq : (β / p) * (p * ‖U f‖ ^ 2) = β * ‖U f‖ ^ 2 := by field_simp
    rw [heq] at h
    nlinarith [h₀ f]
  have hnorm := mul_le_mul_of_nonneg_left
    (weighted_two_term_norm p β c hp hβ hc (J f) (J (U f))) hρ.le
  have hprod := mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ c ^ 2 + p / β by positivity)
  nlinarith

/-- The operator-norm form of (mult), with the inverse decomposition made explicit. -/
theorem multiplier_norm_sq_bound (p β ρ c : ℝ) (hp : 0 < p) (hβ : 0 < β)
    (hρ : 0 < ρ) (hc : 0 ≤ c) (U J R : E →L[ℝ] E)
    (hR : ∀ f, R f = c • J f - J (U f))
    (h₀ : ∀ f, ρ * ‖J f‖ ^ 2 ≤ p * ‖f‖ ^ 2 - β * ‖U f‖ ^ 2)
    (h₁ : ∀ f, ρ * ‖J (U f)‖ ^ 2 ≤ p * ‖U f‖ ^ 2) :
    ‖R‖ ^ 2 ≤ (p / ρ) * (c ^ 2 + p / β) := by
  let K := (p / ρ) * (c ^ 2 + p / β)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (f : E) : ‖R f‖ ^ 2 ≤ K * ‖f‖ ^ 2 := by
    have h := multiplier_pointwise_bound p β ρ c hp hβ hρ hc U J h₀ h₁ f
    rw [← hR] at h
    have heq : ρ * (K * ‖f‖ ^ 2) = p * (c ^ 2 + p / β) * ‖f‖ ^ 2 := by
      dsimp [K]
      field_simp
    rw [← heq] at h
    exact (mul_le_mul_iff_right₀ hρ).mp h
  have hop : ‖R‖ ≤ Real.sqrt K := by
    apply R.opNorm_le_bound (Real.sqrt_nonneg K)
    intro f
    have hs : ‖R f‖ ^ 2 ≤ (Real.sqrt K * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK]
      exact hpoint f
    nlinarith [norm_nonneg (R f), mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg f)]
  nlinarith [Real.sq_sqrt hK, norm_nonneg R]

end Proof
