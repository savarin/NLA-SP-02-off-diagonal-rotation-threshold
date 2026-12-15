module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.OperatorDefs
public import Spectral.Spectral.Intrinsic

/-! # Paper Section 3, Step 1: the common self-adjoint domain -/

@[expose] public section

open scoped LinearPMap

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Bounded perturbation does not change the domain of the adjoint. -/
theorem boundedPerturbation_adjoint_domain (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) :
    (boundedPerturbation A V)†.domain = A†.domain := by
  ext y
  rw [LinearPMap.mem_adjoint_domain_iff, LinearPMap.mem_adjoint_domain_iff]
  change Continuous (fun x : A.domain => inner ℂ y (A x + V (x : E))) ↔
    Continuous (fun x : A.domain => inner ℂ y (A x))
  have hV : Continuous (fun x : A.domain => inner ℂ y (V (x : E))) :=
    ((innerSL ℂ y).comp (V.comp A.domain.subtypeL)).continuous
  constructor
  · intro h
    convert h.sub hV using 1
    funext x
    simp only [Pi.sub_apply, inner_add_right, add_sub_cancel_right]
  · intro h
    convert h.add hV using 1
    funext x
    simp only [Pi.add_apply, inner_add_right]

/-- A bounded self-adjoint perturbation preserves self-adjointness on the original domain. -/
theorem boundedPerturbation_isSelfAdjoint (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (boundedPerturbation A V) := by
  have hformal : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  apply LinearPMap.isSelfAdjoint_def.mpr
  have hdom : (boundedPerturbation A V)†.domain = (boundedPerturbation A V).domain := by
    rw [boundedPerturbation_adjoint_domain, LinearPMap.isSelfAdjoint_def.mp hA]
    rfl
  apply LinearPMap.ext hdom
  intro y hyAdj hy
  apply LinearPMap.adjoint_apply_eq (T := boundedPerturbation A V) hA.dense_domain
  intro x
  change y ∈ A.domain at hy
  change A.domain at x
  change inner ℂ (A ⟨y, hy⟩ + V y) (x : E) =
    inner ℂ y (A x + V (x : E))
  rw [inner_add_left, inner_add_right]
  exact congrArg₂ (· + ·) (hformal ⟨y, hy⟩ x) (hV.isSymmetric y (x : E))

/-- Both spectral representations exist without a spectral-measure premise or a norm restriction. -/
theorem boundedPerturbation_spectral_representations
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) :
    ∃ EA EB : PVM E, EA.Represents A ∧ EB.Represents (boundedPerturbation A V) := by
  obtain ⟨EA, hEA, _⟩ := spectral_theorem_intrinsic A hA
  obtain ⟨EB, hEB, _⟩ := spectral_theorem_intrinsic (boundedPerturbation A V)
    (boundedPerturbation_isSelfAdjoint A hA V hV)
  exact ⟨EA, EB, hEA, hEB⟩

end Proof.Operator
