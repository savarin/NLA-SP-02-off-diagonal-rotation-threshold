module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: scalar spectral support of an eigenvector.

public import Spectral.PVM.Projections
public import Spectral.Spectral.Intrinsic

/-! # Spectral projections on eigenvectors -/

@[expose] public section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem PVM.Represents.ae_eq_eigenvalue (P : PVM E) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) (hP : P.Represents A) (x : A.domain) (c : ℝ)
    (hx : A x = (c : ℂ) • (x : E)) : ∀ᵐ r ∂P.scalarMeasure (x : E), r = c := by
  have heq := hP.unboundedIntegral_eq hA
  have hxD : (x : E) ∈ (P.unboundedIntegral ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.measurable).domain := by rw [heq]; exact x.property
  have hval : P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable
      ⟨(x : E), hxD⟩ = A x := (LinearPMap.ext_iff.mp heq).2 (hf := hxD) (hg := x.property)
  have hid := P.ofReal_norm_sq_integral_sub_unboundedIntegral (fun _ : ℝ => (c : ℂ))
    measurable_const ⟨‖(c : ℂ)‖, fun _ => le_rfl⟩ ((↑) : ℝ → ℂ)
    Complex.continuous_ofReal.measurable ⟨(x : E), hxD⟩
  rw [P.integral_const_eq, smul_apply,
    one_apply_eq_self, hval, hx, sub_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] at hid
  have hm : Measurable (fun r : ℝ => (‖(c : ℂ) - (r : ℂ)‖₊ ^ 2 : ENNReal)) :=
    ((measurable_const.sub
      Complex.continuous_ofReal.measurable).nnNorm.pow_const 2).coe_nnreal_ennreal
  have hae := (lintegral_eq_zero_iff hm).mp hid.symm
  filter_upwards [hae] with r hr
  have hsq : ‖(c : ℂ) - (r : ℂ)‖ ^ 2 = 0 := by
    have h := congrArg ENNReal.toReal hr
    simpa using h
  have hn : ‖(c : ℂ) - (r : ℂ)‖ = 0 := by nlinarith [norm_nonneg ((c : ℂ) - (r : ℂ))]
  exact (Complex.ofReal_inj.mp (sub_eq_zero.mp (norm_eq_zero.mp hn))).symm

theorem PVM.Represents.proj_apply_of_eigenvalue_mem (P : PVM E) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) (hP : P.Represents A) (x : A.domain) (c : ℝ)
    (hx : A x = (c : ℂ) • (x : E)) (S : Set ℝ) (hS : MeasurableSet S) (hc : c ∈ S) :
    P.proj S (x : E) = (x : E) := by
  have hproj : P.proj S (x : E) = P.proj Set.univ (x : E) := by
    apply P.proj_apply_congr_ae S Set.univ hS MeasurableSet.univ
    filter_upwards [PVM.Represents.ae_eq_eigenvalue P A hA hP x c hx] with r hr
    simp only [hr, hc, Set.mem_univ]
  rwa [P.univ, one_apply_eq_self] at hproj

open Classical in
/-- On an eigenvector a Borel spectral projection is its usual zero/one multiplier. -/
theorem PVM.Represents.proj_apply_of_eigenvalue (P : PVM E) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) (hP : P.Represents A) (x : A.domain) (c : ℝ)
    (hx : A x = (c : ℂ) • (x : E)) (S : Set ℝ) (hS : MeasurableSet S) :
    P.proj S (x : E) = (if c ∈ S then (1 : ℂ) else 0) • (x : E) := by
  classical
  by_cases hc : c ∈ S
  · rw [ite_eq_left hc, one_smul]
    exact PVM.Represents.proj_apply_of_eigenvalue_mem P A hA hP x c hx S hS hc
  · rw [ite_eq_right hc, zero_smul]
    have hproj : P.proj S (x : E) = P.proj ∅ (x : E) := by
      apply P.proj_apply_congr_ae S ∅ hS MeasurableSet.empty
      filter_upwards [PVM.Represents.ae_eq_eigenvalue P A hA hP x c hx] with r hr
      simp only [hr, hc, Set.notMem_empty]
    rwa [P.empty, zero_apply] at hproj
