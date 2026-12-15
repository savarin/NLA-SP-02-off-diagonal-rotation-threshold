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
# The off-diagonal threshold for spectral-subspace rotation

SP-02 for Hermitian matrices and arbitrary complex Hilbert spaces, including unbounded self-adjoint A.
Both forms prove the catalog bound, a universal constant, and scaled sharpness for every positive gap.
The operator assertions include existence and test every representing PVM pair. Norms are operator norms.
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

universe u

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

/-- Transport a library spectral measure to the complete, inline boundary definition. -/
def OperatorPVM.ofRoot (P : _root_.PVM E) : OperatorPVM E where
  proj := P.proj
  isOrthogonalProjection := P.isOrthogonalProjection
  empty := P.empty
  univ := P.univ
  inter := P.inter
  countably_additive := P.countably_additive

/-- Transport an inline boundary measure to the reusable library. -/
def OperatorPVM.toRoot (P : OperatorPVM E) : _root_.PVM E where
  proj := P.proj
  isOrthogonalProjection := P.isOrthogonalProjection
  empty := P.empty
  univ := P.univ
  inter := P.inter
  countably_additive := P.countably_additive

/-- The operator target's two representing measures exist for every self-adjoint `A` and `V`.
No gap, smallness or pre-existing spectral-measure premise is needed. -/
theorem operator_spectral_representations (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) :
    ∃ EA EB : OperatorPVM E, EA.Represents A ∧ EB.Represents (boundedPerturbation A V) := by
  obtain ⟨EA, EB, hEA, hEB⟩ :=
    Proof.Operator.boundedPerturbation_spectral_representations A hA V hV
  refine ⟨OperatorPVM.ofRoot EA, OperatorPVM.ofRoot EB, ?_, ?_⟩
  · exact hEA
  · exact hEB

/-- Boundary representations of the same self-adjoint operator have identical Borel projections. -/
theorem OperatorPVM.proj_eq_of_represents (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P Q : OperatorPVM E) (hP : P.Represents A) (hQ : Q.Represents A)
    (S : Set ℝ) (hS : MeasurableSet S) : P.proj S = Q.proj S := by
  have hP' : (OperatorPVM.toRoot P).Represents A := hP
  have hQ' : (OperatorPVM.toRoot Q).Represents A := hQ
  exact hP'.proj_eq_on_measurable hA hQ' S hS

/-- The catalog result on arbitrary complex Hilbert spaces, including unbounded A. -/
theorem operator_off_diagonal_threshold : operatorOffDiagonalThresholdStatement (E := E) := by
  obtain ⟨C, hC, hsepC⟩ := Proof.exists_spectral_separation_constant
  intro A V hA hV σ τ hσ hτ hcσ _ hspec d hd hsep hsmall
  refine ⟨operator_spectral_representations A hA V hV, ?_⟩
  intro P Q hP hQ hoff0 hoff1
  have hspec' : Proof.Operator.operatorSpectrum A ⊆ σ ∪ τ := by
    intro t ht
    change t ∈ operatorSpectrum A at ht
    rwa [hspec] at ht
  have hb := Proof.Operator.uniform_bound C hC hsepC A hA V hV σ τ hcσ.measurableSet hσ hτ
    hspec' d hd hsep (OperatorPVM.toRoot P) (OperatorPVM.toRoot Q) hP hQ hoff0 hoff1 hsmall
  exact hb.trans_lt (Proof.uniformTheta_bounds C hC).2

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
  obtain ⟨C, hC, hsepC⟩ := Proof.exists_spectral_separation_constant
  refine ⟨Proof.uniformTheta C, (Proof.uniformTheta_bounds C hC).1,
    (Proof.uniformTheta_bounds C hC).2, ?_⟩
  intro H _ _ _ A V hA hV σ τ hσ hτ hcσ _ hspec d hd hsep hsmall
  refine ⟨operator_spectral_representations A hA V hV, ?_⟩
  intro P Q hP hQ hoff0 hoff1
  have hspec' : Proof.Operator.operatorSpectrum A ⊆ σ ∪ τ := by
    intro t ht
    change t ∈ operatorSpectrum A at ht
    rwa [hspec] at ht
  exact Proof.Operator.uniform_bound C hC hsepC A hA V hV σ τ hcσ.measurableSet hσ hτ
    hspec' d hd hsep (OperatorPVM.toRoot P) (OperatorPVM.toRoot Q) hP hQ hoff0 hoff1 hsmall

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
  obtain ⟨A, V, S, T, hA, hV, hS, hT, hcS, hcT, hspec, hsep, hnorm, hex, hbound⟩ :=
    Proof.Operator.off_diagonal_threshold_sharp d hd
  refine ⟨A, V, S, T, hA, hV, hS, hT, hcS, hcT, hspec, hsep, hnorm, ?_, ?_⟩
  · obtain ⟨P, Q, hP, hQ⟩ := hex
    exact ⟨OperatorPVM.ofRoot P, OperatorPVM.ofRoot Q, hP, hQ⟩
  · intro P Q hP hQ
    exact hbound (OperatorPVM.toRoot P) (OperatorPVM.toRoot Q) hP hQ

end Operators

end NLA.SP02
