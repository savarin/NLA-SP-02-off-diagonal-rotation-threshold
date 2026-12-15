module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.OperatorPerturbation

/-! # Bounded operators as total partial operators, with the same resolvent spectrum -/

@[expose] public section

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def fullOperator (T : E →L[ℂ] E) : E →ₗ.[ℂ] E := T.toLinearMap.toPMap ⊤

theorem fullOperator_isSelfAdjoint (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (fullOperator T) := by
  rw [LinearPMap.isSelfAdjoint_def]
  change (T.toPMap ⊤).adjoint = T.toPMap ⊤
  rw [T.toPMap_adjoint_eq_adjoint_toPMap_of_dense (by simp)]
  change (star T).toPMap ⊤ = T.toPMap ⊤
  rw [hT.star_eq]

omit [CompleteSpace E] in
theorem fullOperator_add (T V : E →L[ℂ] E) :
    fullOperator (T + V) = boundedPerturbation (fullOperator T) V := by
  apply LinearPMap.ext rfl
  intro x _ _
  rfl

omit [CompleteSpace E] in
theorem operatorSpectrum_fullOperator (T : E →L[ℂ] E) :
    operatorSpectrum (fullOperator T) = spectrum ℝ T := by
  ext r
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum.mem_iff]
  change (¬ ∃ (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ (fullOperator T).domain),
    (∀ y, fullOperator T ⟨R y, hR y⟩ - (r : ℂ) • R y = y) ∧
    ∀ x : (fullOperator T).domain,
      R (fullOperator T x - (r : ℂ) • (x : E)) = (x : E)) ↔
    ¬ IsUnit ((r : ℂ) • (1 : E →L[ℂ] E) - T)
  rw [show (r : ℂ) • (1 : E →L[ℂ] E) - T = -(T - (r : ℂ) • 1) by abel,
    IsUnit.neg_iff]
  apply not_congr
  constructor
  · rintro ⟨R, hR, hleft, hright⟩
    have hTR : (T - (r : ℂ) • 1) * R = 1 := by
      ext y
      exact hleft y
    have hRT : R * (T - (r : ℂ) • 1) = 1 := by
      ext x
      exact hright ⟨x, Submodule.mem_top⟩
    exact ⟨⟨T - (r : ℂ) • 1, R, hTR, hRT⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨(↑(u⁻¹) : E →L[ℂ] E), (fun _ => Submodule.mem_top), ?_, ?_⟩
    · intro y
      have h := congrArg (fun R : E →L[ℂ] E => R y) u.val_inv
      rw [hu] at h
      exact h
    · intro x
      have h := congrArg (fun R : E →L[ℂ] E => R (x : E)) u.inv_val
      rw [hu] at h
      exact h

end Proof.Operator
