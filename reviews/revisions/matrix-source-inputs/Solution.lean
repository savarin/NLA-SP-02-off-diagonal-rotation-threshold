module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# The off-diagonal threshold for spectral-subspace rotation (unfinished Solution)

SP-02 for Hermitian matrices, with the open-neighborhood projection used in the catalog.
The three targets are the catalog assertion, a dimension-independent constant, and the
explicit two-dimensional example at the endpoint. Norms are operator norms.
-/

@[expose] public section

namespace NLA.SP02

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

/-- The catalog's assertion, for arbitrary finite dimension and separated spectral sets. -/
theorem off_diagonal_threshold (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (σ τ : Set ℝ) (hσ : σ.Nonempty) (hτ : τ.Nonempty)
    (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|)
    (hoff₀ : spectralProjection A hA σ * V * spectralProjection A hA σ = 0)
    (hoff₁ : (1 - spectralProjection A hA σ) * V * (1 - spectralProjection A hA σ) = 0)
    (hV_lt : ‖V‖ < (Real.sqrt 3 / 2) * d) :
    ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ < 1 := by
  exact Proof.off_diagonal_threshold A V hA hV σ τ hspec d hd hsep hoff₀ hoff₁ hV_lt

/-- One constant is chosen before the dimension, matrices, spectral split, and gap. -/
theorem off_diagonal_threshold_uniform :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ (n : ℕ) (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
        (hV : V.IsHermitian) (σ τ : Set ℝ), σ.Nonempty → τ.Nonempty →
        Set.range hA.eigenvalues = σ ∪ τ →
        ∀ (d : ℝ), 0 < d → (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) →
        spectralProjection A hA σ * V * spectralProjection A hA σ = 0 →
        (1 - spectralProjection A hA σ) * V * (1 - spectralProjection A hA σ) = 0 →
        ‖V‖ < (Real.sqrt 3 / 2) * d →
        ‖spectralProjection A hA σ -
          spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ ≤ θ := by
  exact Proof.off_diagonal_threshold_uniform

/-- `A = diag(0,d)` in the endpoint example at gap d. -/
def sharpA (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, (d : ℂ)]

/-- The two off-diagonal entries are `sqrt(3)d/2`. -/
noncomputable def sharpV (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (((Real.sqrt 3 / 2) * d : ℝ) : ℂ); (((Real.sqrt 3 / 2) * d : ℝ) : ℂ), 0]

/-- For every positive gap, the endpoint example has Q=0 and projection distance one. -/
theorem off_diagonal_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (hA : (sharpA d).IsHermitian) (hV : (sharpV d).IsHermitian),
      Set.range hA.eigenvalues = ({0} : Set ℝ) ∪ {d} ∧
      (∀ s ∈ ({0} : Set ℝ), ∀ t ∈ ({d} : Set ℝ), d ≤ |s - t|) ∧
      spectralProjection (sharpA d) hA {0} * sharpV d * spectralProjection (sharpA d) hA {0} = 0 ∧
      (1 - spectralProjection (sharpA d) hA {0}) * sharpV d *
        (1 - spectralProjection (sharpA d) hA {0}) = 0 ∧
      ‖sharpV d‖ = (Real.sqrt 3 / 2) * d ∧
      spectralProjection (sharpA d + sharpV d) (hA.add hV)
        (openNeighborhood {0} (d / 2)) = 0 ∧
      ‖spectralProjection (sharpA d) hA {0} -
        spectralProjection (sharpA d + sharpV d) (hA.add hV)
          (openNeighborhood {0} (d / 2))‖ = 1 := by
  exact Proof.off_diagonal_threshold_sharp d hd

end NLA.SP02
