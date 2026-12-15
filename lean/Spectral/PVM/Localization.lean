module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: bounded spectral support controls the coordinate operator.

public import Spectral.PVM.Convergence

/-! # Domain and norm estimates on bounded spectral subspaces -/

@[expose] public section

open Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem PVM.ae_mem_of_proj_eq (P : PVM E) (S : Set ℝ) (hS : MeasurableSet S)
    (x : E) (hx : P.proj S x = x) : ∀ᵐ r ∂P.scalarMeasure x, r ∈ S := by
  have hμ := P.scalarMeasure_proj x S hS
  rw [hx] at hμ
  rw [hμ]
  exact ae_restrict_mem hS

/-- Bounded spectral support puts a vector in the coordinate operator's actual domain. -/
theorem PVM.mem_coordinate_domain_of_bounded_support (P : PVM E)
    (S : Set ℝ) (hS : MeasurableSet S) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ r ∈ S, |r| ≤ C) (x : E) (hx : P.proj S x = x) :
    x ∈ (P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable).domain := by
  rw [P.mem_domain_unboundedIntegral]
  have hle : (∫⁻ r, ‖(r : ℂ)‖₊ ^ 2 ∂P.scalarMeasure x) ≤
      ENNReal.ofReal (C ^ 2) * P.scalarMeasure x Set.univ := by
    calc
      (∫⁻ r, ‖(r : ℂ)‖₊ ^ 2 ∂P.scalarMeasure x) ≤
          ∫⁻ _r : ℝ, ENNReal.ofReal (C ^ 2) ∂P.scalarMeasure x := by
        apply lintegral_mono_ae
        filter_upwards [P.ae_mem_of_proj_eq S hS x hx] with r hr
        calc
          (‖(r : ℂ)‖₊ ^ 2 : ENNReal) = ENNReal.ofReal (‖(r : ℂ)‖ ^ 2) := by
            rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
              eNorm_eq_nnNorm]
          _ ≤ ENNReal.ofReal (C ^ 2) := ENNReal.ofReal_le_ofReal
            ((sq_le_sq₀ (norm_nonneg _) hC).2 (by
              simpa only [Complex.norm_real, Real.norm_eq_abs] using hbound r hr))
      _ = ENNReal.ofReal (C ^ 2) * P.scalarMeasure x Set.univ := lintegral_const _
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (P.scalarMeasure_lt_top x _))

/-- A vector spectrally supported within distance `ε` of `r` satisfies the shifted norm estimate. -/
theorem PVM.norm_coordinate_sub_le_of_support (P : PVM E)
    (S : Set ℝ) (hS : MeasurableSet S) (r ε : ℝ) (hε : 0 ≤ ε)
    (hbound : ∀ s ∈ S, |s - r| ≤ ε) (x : E) (hx : P.proj S x = x) :
    ∃ hxD : x ∈ (P.unboundedIntegral ((↑) : ℝ → ℂ)
        Complex.continuous_ofReal.measurable).domain,
      ‖P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable ⟨x, hxD⟩ -
        (r : ℂ) • x‖ ≤ ε * ‖x‖ := by
  have habs (s : ℝ) (hs : s ∈ S) : |s| ≤ ε + |r| := by
    have h := abs_sub_le s r 0
    rw [sub_zero, sub_zero] at h
    linarith [hbound s hs]
  have hxD := P.mem_coordinate_domain_of_bounded_support S hS (ε + |r|)
    (by positivity) habs x hx
  refine ⟨hxD, ?_⟩
  let z : (P.unboundedIntegral ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.measurable).domain := ⟨x, hxD⟩
  have hconst : P.integral (fun _ : ℝ => (r : ℂ)) measurable_const
      ⟨‖(r : ℂ)‖, fun _ => le_rfl⟩ = (r : ℂ) • 1 := by
    calc
      P.integral (fun _ : ℝ => (r : ℂ)) measurable_const ⟨‖(r : ℂ)‖, fun _ => le_rfl⟩ =
          P.simpleIntegral (SimpleFunc.const ℝ (r : ℂ)) :=
        P.integral_simpleFunc (SimpleFunc.const ℝ (r : ℂ)) ⟨‖(r : ℂ)‖, fun _ => le_rfl⟩
      _ = (r : ℂ) • 1 := P.simpleIntegral_const _
  have hid := P.ofReal_norm_sq_integral_sub_unboundedIntegral (fun _ : ℝ => (r : ℂ))
    measurable_const ⟨‖(r : ℂ)‖, fun _ => le_rfl⟩ ((↑) : ℝ → ℂ)
    Complex.continuous_ofReal.measurable z
  rw [hconst, smul_apply, one_apply_eq_self] at hid
  have hup : (∫⁻ s, ‖(r : ℂ) - (s : ℂ)‖₊ ^ 2 ∂P.scalarMeasure x) ≤
      ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) := by
    calc
      (∫⁻ s, ‖(r : ℂ) - (s : ℂ)‖₊ ^ 2 ∂P.scalarMeasure x) ≤
          ∫⁻ _s : ℝ, ENNReal.ofReal (ε ^ 2) ∂P.scalarMeasure x := by
        apply lintegral_mono_ae
        filter_upwards [P.ae_mem_of_proj_eq S hS x hx] with s hs
        calc
          (‖(r : ℂ) - (s : ℂ)‖₊ ^ 2 : ENNReal) =
              ENNReal.ofReal (‖(r : ℂ) - (s : ℂ)‖ ^ 2) := by
            rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
              eNorm_eq_nnNorm]
          _ ≤ ENNReal.ofReal (ε ^ 2) := ENNReal.ofReal_le_ofReal
            ((sq_le_sq₀ (norm_nonneg _) hε).2 (by
              simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                abs_sub_comm] using hbound s hs))
      _ = ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (‖x‖ ^ 2) := by
        rw [lintegral_const, P.scalarMeasure_univ]
  rw [← hid, ← ENNReal.ofReal_mul (sq_nonneg ε)] at hup
  have hsq : ‖(r : ℂ) • x -
      P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable z‖ ^ 2 ≤
      ε ^ 2 * ‖x‖ ^ 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hup
  rw [norm_sub_rev] at hsq
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  simpa only [mul_pow] using hsq
