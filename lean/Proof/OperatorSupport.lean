module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.OperatorDefs
public import Spectral.Spectral.Intrinsic
public import Spectral.PVM.Localization
public import Mathlib.MeasureTheory.Measure.Support

/-! # Scalar spectral measures are supported on the real resolvent spectrum -/

@[expose] public section

open MeasureTheory

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A real resolvent point has an open neighborhood with zero spectral projection. -/
theorem proj_ball_eq_zero_of_not_mem_spectrum (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P : PVM E) (hP : P.Represents A) (r : ℝ) (hr : r ∉ operatorSpectrum A) :
    ∃ ε : ℝ, 0 < ε ∧ P.proj (Metric.ball r ε) = 0 := by
  classical
  change ¬¬ ∃ (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain),
    (∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) ∧
      ∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E) at hr
  obtain ⟨R, hR, _, hright⟩ := not_not.mp hr
  let ε := (2 * (‖R‖ + 1))⁻¹
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : ‖R‖ * ε < 1 := by
    change ‖R‖ / (2 * (‖R‖ + 1)) < 1
    rw [div_lt_iff₀ (by positivity)]
    linarith [norm_nonneg R]
  have hmeas : MeasurableSet (Metric.ball r ε) := Metric.isOpen_ball.measurableSet
  have hbound : ∀ s ∈ Metric.ball r ε, |s - r| ≤ ε := by
    intro s hs
    exact (by simpa only [Metric.mem_ball, Real.dist_eq] using hs : |s - r| < ε).le
  refine ⟨ε, hε, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  let z := P.proj (Metric.ball r ε) x
  change z = 0
  have hz : P.proj (Metric.ball r ε) z = z := by
    change (P.proj (Metric.ball r ε) * P.proj (Metric.ball r ε)) x = P.proj _ x
    rw [(P.isOrthogonalProjection _ hmeas).2]
  obtain ⟨hzD, hnorm⟩ := P.norm_coordinate_sub_le_of_support
    (Metric.ball r ε) hmeas r ε hε.le hbound z hz
  have hcoord := hP.unboundedIntegral_eq hA
  have hzA : z ∈ A.domain := by rw [← hcoord]; exact hzD
  have hval : P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable
      ⟨z, hzD⟩ = A ⟨z, hzA⟩ := (LinearPMap.ext_iff.mp hcoord).2 (hf := hzD) (hg := hzA)
  rw [hval] at hnorm
  have hzz : ‖z‖ ≤ (‖R‖ * ε) * ‖z‖ := by
    calc
      ‖z‖ = ‖R (A ⟨z, hzA⟩ - (r : ℂ) • z)‖ := congrArg norm (hright ⟨z, hzA⟩).symm
      _ ≤ ‖R‖ * ‖A ⟨z, hzA⟩ - (r : ℂ) • z‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (ε * ‖z‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = (‖R‖ * ε) * ‖z‖ := (mul_assoc _ _ _).symm
  by_contra hz0
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hone : 1 ≤ ‖R‖ * ε := (mul_le_mul_iff_left₀ hp).mp (by simpa only [one_mul] using hzz)
  exact (not_le_of_gt hsmall) hone

theorem scalarMeasure_support_subset_spectrum (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P : PVM E) (hP : P.Represents A) (x : E) :
    (P.scalarMeasure x).support ⊆ operatorSpectrum A := by
  intro r hr
  by_contra hnot
  obtain ⟨ε, hε, hproj⟩ := proj_ball_eq_zero_of_not_mem_spectrum A hA P hP r hnot
  have hzero : P.scalarMeasure x (Metric.ball r ε) = 0 := by
    rw [P.scalarMeasure_apply x _ Metric.isOpen_ball.measurableSet, PVM.scalarContent,
      hproj, zero_apply,
      inner_zero_left, Complex.zero_re, ENNReal.ofReal_zero]
  have hpos := (Measure.mem_support_iff_forall r).mp hr
    (Metric.ball r ε) (Metric.ball_mem_nhds r hε)
  exact (ne_of_gt hpos) hzero

/-- The resolvent spectrum is a full-measure set for every scalar spectral measure. -/
theorem ae_mem_operatorSpectrum (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P : PVM E) (hP : P.Represents A) (x : E) :
    ∀ᵐ r ∂P.scalarMeasure x, r ∈ operatorSpectrum A := by
  filter_upwards [Measure.support_mem_ae (μ := P.scalarMeasure x)] with r hr
  exact scalarMeasure_support_subset_spectrum A hA P hP x hr

end Proof.Operator
