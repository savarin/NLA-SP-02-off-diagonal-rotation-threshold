module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.GroupKernel
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Scalar identities in the Gram pairing, Section 4

These are the two displayed kernel simplifications in the proof of Proposition 4.
The matrix Gram inequalities and their pairing still need to be constructed from eigenvectors.
-/

@[expose] public section

namespace Proof.GroupParameters

variable (g : GroupParameters)

/-- The kernel on the σ rows reduces to a manifest multiple of A. -/
theorem sigma_pairing_identity (r : ℝ) {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    ((r + g.a * u) * (r + g.a * w) -
      g.a * (u + w) * (2 * r + g.a * (u + w)) / 2) * g.kernelA u w -
      (3 / 4) * g.kernelB u w = (r ^ 2 - g.H ^ 2) * g.kernelA u w := by
  rw [g.kernelAB_identity hu hw]
  ring

/-- The kernel on the Σ rows is exactly the one in Lemma 3. -/
theorem tau_pairing_identity (r : ℝ) {u w : ℝ} (hu : |u| < 1) (hw : |w| < 1) :
    (r + g.a * u) * (r + g.a * w) * g.kernelB u w +
      (g.a * (u + w) * (2 * r + g.a * (u + w)) / 2 - 3 / 4) * g.kernelA u w =
      ((r + g.a * u) * (r + g.a * w) - 3 / 4) * g.kernelF u w +
        (g.H ^ 2 - r ^ 2) * g.kernelA u w := by
  have hsum := g.kernelA_add_kernelB u w
  have hab := g.kernelAB_identity hu hw
  linear_combination ((r + g.a * u) * (r + g.a * w) - 3 / 4) * hsum + hab

end Proof.GroupParameters
