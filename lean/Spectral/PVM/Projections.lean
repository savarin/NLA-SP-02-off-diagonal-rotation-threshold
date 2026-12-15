module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: spectral projections depend only on scalar almost-everywhere sets.

public import Spectral.PVM.Convergence

/-! # Almost-everywhere identities of spectral projections -/

@[expose] public section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem PVM.proj_apply_congr_ae (P : PVM E) (S T : Set ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (x : E)
    (hST : ∀ᵐ r ∂P.scalarMeasure x, r ∈ S ↔ r ∈ T) : P.proj S x = P.proj T x := by
  classical
  let f := SimpleFunc.piecewise S hS (SimpleFunc.const ℝ (1 : ℂ)) (SimpleFunc.const ℝ 0)
  let g := SimpleFunc.piecewise T hT (SimpleFunc.const ℝ (1 : ℂ)) (SimpleFunc.const ℝ 0)
  have hf : ∀ r, ‖f r‖ ≤ 1 := by
    intro r
    simp [f, SimpleFunc.piecewise_apply]
    split_ifs <;> norm_num
  have hg : ∀ r, ‖g r‖ ≤ 1 := by
    intro r
    simp [g, SimpleFunc.piecewise_apply]
    split_ifs <;> norm_num
  have hfi : P.integral f f.measurable ⟨1, hf⟩ = P.proj S := by
    rw [P.integral_simpleFunc]
    exact (P.simpleIntegral_piecewise_const S hS 1).trans (one_smul ℂ _)
  have hgi : P.integral g g.measurable ⟨1, hg⟩ = P.proj T := by
    rw [P.integral_simpleFunc]
    exact (P.simpleIntegral_piecewise_const T hT 1).trans (one_smul ℂ _)
  rw [← hfi, ← hgi]
  apply P.integral_apply_congr_ae f g f.measurable g.measurable ⟨1, hf⟩ ⟨1, hg⟩ x
  filter_upwards [hST] with r hr
  simp only [f, g, SimpleFunc.piecewise_apply, SimpleFunc.const_apply]
  simp only [hr]

theorem PVM.proj_eq_of_ae_eq (P : PVM E) (S T : Set ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hST : ∀ x : E, ∀ᵐ r ∂P.scalarMeasure x, r ∈ S ↔ r ∈ T) : P.proj S = P.proj T := by
  ext x
  exact P.proj_apply_congr_ae S T hS hT x (hST x)

theorem PVM.proj_eq_one_of_ae_mem (P : PVM E) (S : Set ℝ) (hS : MeasurableSet S)
    (hmem : ∀ x : E, ∀ᵐ r ∂P.scalarMeasure x, r ∈ S) : P.proj S = 1 := by
  rw [← P.univ]
  apply P.proj_eq_of_ae_eq S Set.univ hS MeasurableSet.univ
  intro x
  filter_upwards [hmem x] with r hr
  simp only [hr, Set.mem_univ]
