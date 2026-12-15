module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Partial operators, bounded perturbations and the real resolvent spectrum -/

@[expose] public section

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Add a bounded operator on exactly the original domain. -/
def boundedPerturbation (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) : E →ₗ.[ℂ] E where
  domain := A.domain
  toFun := A.toFun + V.toLinearMap.comp A.domain.subtype

/-- The real spectrum: failure of an everywhere-defined bounded two-sided resolvent.
The range condition makes both identities meaningful even when `A` is unbounded. -/
def operatorSpectrum (A : E →ₗ.[ℂ] E) : Set ℝ :=
  {r | ¬ ∃ (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain),
    (∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) ∧
    ∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E)}

end Proof.Operator
