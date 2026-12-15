module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-! Definitions repeated verbatim from the independent Challenge. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

open scoped Classical in
/-- The spectral projection `E_A(S)`, in the conventions of the neighboring SP-01 formalization. -/
noncomputable def spectralProjection (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => if hA.eigenvalues i ∈ S then (1 : ℂ) else 0) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- `O_r(S)`: points closer than `r` to some point of `S`. -/
def openNeighborhood (S : Set ℝ) (r : ℝ) : Set ℝ :=
  {x | ∃ s ∈ S, |x - s| < r}

/-- `A = diag(0,d)` in the endpoint example at gap d. -/
def sharpA (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (d : ℂ)]

/-- The two off-diagonal entries are `sqrt(3)d/2`. -/
noncomputable def sharpV (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (((Real.sqrt 3 / 2) * d : ℝ) : ℂ); (((Real.sqrt 3 / 2) * d : ℝ) : ℂ), 0]

end Proof
