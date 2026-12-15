module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.Defs
import Mathlib.Tactic.NoncommRing

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Off-diagonal algebra, Section 4

The two zero diagonal blocks imply the anticommutator identity used in (third).
No commutativity or Hermitian assumption is needed for this algebraic step.
-/

@[expose] public section

namespace Proof

/-- Recover the two off-diagonal blocks. -/
theorem offDiagonal_decomposition {R : Type*} [Ring R] (P V : R)
    (h₀ : P * V * P = 0) (h₁ : (1 - P) * V * (1 - P) = 0) :
    V = P * V * (1 - P) + (1 - P) * V * P := by
  have h : V = P * V * P + P * V * (1 - P) +
      (1 - P) * V * P + (1 - P) * V * (1 - P) := by noncomm_ring
  rw [h₀, h₁] at h
  simpa using h

/-- `V(2P−I)+(2P−I)V=0`, the source of the signed Gram identity. -/
theorem offDiagonal_anticommute {R : Type*} [Ring R] (P V : R)
    (h₀ : P * V * P = 0) (h₁ : (1 - P) * V * (1 - P) = 0) :
    V * (2 * P - 1) + (2 * P - 1) * V = 0 := by
  have h : V * (2 * P - 1) + (2 * P - 1) * V =
      2 * (P * V * P - (1 - P) * V * (1 - P)) := by noncomm_ring
  rw [h, h₀, h₁]
  simp

end Proof
