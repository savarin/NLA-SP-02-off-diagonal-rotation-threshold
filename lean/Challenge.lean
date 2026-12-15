module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# The off-diagonal threshold for spectral-subspace rotation

SP-02 for Hermitian matrices, with the open-neighborhood projection used in the catalog.
The three targets are the catalog assertion, a dimension-independent constant, and the
explicit two-dimensional example at the endpoint. Norms are operator norms.
-/

@[expose] public section

universe u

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
  sorry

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
  sorry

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
  sorry

section Operators

open Function MeasureTheory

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

/-- A projection-valued measure on `ℝ`, countably additive in the strong
operator topology. Its laws are imposed on Borel-measurable sets. -/
structure OperatorPVM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  proj : Set ℝ → (E →L[ℂ] E)
  isOrthogonalProjection : ∀ S, MeasurableSet S →
    IsSelfAdjoint (proj S) ∧ IsIdempotentElem (proj S)
  empty : proj ∅ = 0
  univ : proj Set.univ = 1
  inter : ∀ S T, MeasurableSet S → MeasurableSet T →
    proj (S ∩ T) = proj S * proj T
  countably_additive : ∀ (S : ℕ → Set ℝ),
    (∀ i, MeasurableSet (S i)) →
    Pairwise (Disjoint on S) →
    ∀ x, Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, proj (S i) x)
      Filter.atTop (nhds (proj (⋃ i, S i) x))

/-- `E_pvm` represents `A` when its scalar measures are the diagonal matrix
coefficients of the spectral projections, `A` has precisely their finite
second-moment domain, and the diagonal matrix coefficient of `A` is their
first moment. Complex polarization recovers all mixed matrix coefficients. -/
def OperatorPVM.Represents (E_pvm : OperatorPVM E) (A : E →ₗ.[ℂ] E) : Prop :=
  ∃ scalarMeasure : E → Measure ℝ,
    (∀ (x : E) (S : Set ℝ), MeasurableSet S →
      scalarMeasure x S =
        ENNReal.ofReal ((@inner ℂ E _ (E_pvm.proj S x) x).re)) ∧
    (∀ x : E, x ∈ A.domain ↔
      ∫⁻ t, ‖(t : ℂ)‖₊ ^ 2 ∂(scalarMeasure x) < ⊤) ∧
    (∀ x : A.domain,
      @inner ℂ E _ (x : E) (A x) =
        ∫ t, (t : ℂ) ∂(scalarMeasure (x : E)))

/-- Full operator catalog target. Existence is unconditional; the bound applies to every
representing pair for which the catalog's two off-diagonal block equations hold. -/
def operatorOffDiagonalThresholdStatement : Prop :=
  ∀ (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint V →
    ∀ (σ τ : Set ℝ), σ.Nonempty → τ.Nonempty → IsClosed σ → IsClosed τ →
      operatorSpectrum A = σ ∪ τ → ∀ d : ℝ, 0 < d →
        (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) → ‖V‖ < (Real.sqrt 3 / 2) * d →
          (∃ EA EB : OperatorPVM E, EA.Represents A ∧
            EB.Represents (boundedPerturbation A V)) ∧
          (∀ EA EB : OperatorPVM E, EA.Represents A →
            EB.Represents (boundedPerturbation A V) →
            EA.proj σ * V * EA.proj σ = 0 →
            (1 - EA.proj σ) * V * (1 - EA.proj σ) = 0 →
            ‖EA.proj σ - EB.proj (openNeighborhood σ (d / 2))‖ < 1)

/-- The catalog result on arbitrary complex Hilbert spaces, including unbounded A. -/
theorem operator_off_diagonal_threshold : operatorOffDiagonalThresholdStatement (E := E) := by
  sorry

/-- One constant precedes the Hilbert space and all operator data. -/
theorem operator_off_diagonal_threshold_uniform :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint V →
        ∀ (σ τ : Set ℝ), σ.Nonempty → τ.Nonempty → IsClosed σ → IsClosed τ →
          operatorSpectrum A = σ ∪ τ → ∀ d : ℝ, 0 < d →
            (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) → ‖V‖ < (Real.sqrt 3 / 2) * d →
              (∃ EA EB : OperatorPVM E, EA.Represents A ∧
                EB.Represents (boundedPerturbation A V)) ∧
              (∀ EA EB : OperatorPVM E, EA.Represents A →
                EB.Represents (boundedPerturbation A V) →
                EA.proj σ * V * EA.proj σ = 0 →
                (1 - EA.proj σ) * V * (1 - EA.proj σ) = 0 →
                ‖EA.proj σ - EB.proj (openNeighborhood σ (d / 2))‖ ≤ θ) := by
  sorry

/-- Scaled matrix sharpness as an operator example, for every representing pair. -/
theorem operator_off_diagonal_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (σ τ : Set ℝ),
      IsSelfAdjoint A ∧ IsSelfAdjoint V ∧ σ.Nonempty ∧ τ.Nonempty ∧ IsClosed σ ∧ IsClosed τ ∧
      operatorSpectrum A = σ ∪ τ ∧ (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) ∧
      ‖V‖ = (Real.sqrt 3 / 2) * d ∧
      (∃ EA EB : OperatorPVM (EuclideanSpace ℂ (Fin 2)),
        EA.Represents A ∧ EB.Represents (boundedPerturbation A V)) ∧
      (∀ EA EB : OperatorPVM (EuclideanSpace ℂ (Fin 2)), EA.Represents A →
        EB.Represents (boundedPerturbation A V) →
        EA.proj σ * V * EA.proj σ = 0 ∧
        (1 - EA.proj σ) * V * (1 - EA.proj σ) = 0 ∧
        EB.proj (openNeighborhood σ (d / 2)) = 0 ∧
        ‖EA.proj σ - EB.proj (openNeighborhood σ (d / 2))‖ = 1) := by
  sorry

end Operators

end NLA.SP02
