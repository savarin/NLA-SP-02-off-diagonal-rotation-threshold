module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: identify the phase group of any intrinsic representation.

public import Spectral.Spectral.Intrinsic

/-! # The spectral phase group is independent of the chosen representation -/

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem PVM.Represents.phaseUnitaryGroup_eq {P : PVM E} {A : E →ₗ.[ℂ] E}
    (hrep : P.Represents A) (hA : IsSelfAdjoint A) :
    P.phaseUnitaryGroup = selfAdjoint_generates_unitary_group A hA := by
  apply phaseGroups_eq_of_generator_eq
  · rw [P.phaseUnitaryGroup_generator, hrep.unboundedIntegral_eq hA,
      selfAdjoint_generates_unitary_group_generator]
  · rw [P.phaseUnitaryGroup_generator, hrep.unboundedIntegral_eq hA]
    exact hA.dense_domain.denseRange_subtypeVal
