module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.OperatorBounded
public import Proof.SpectralBounds
public import Proof.Sharpness
public import Spectral.PVM.Eigenvector
public import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # The Hermitian-matrix instance of the partial-operator spectral theorem -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Proof.Operator

variable {n : ℕ}

noncomputable def matrixOperator (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ.[ℂ] EuclideanSpace ℂ (Fin n) :=
  fullOperator ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M)

theorem matrixOperator_isSelfAdjoint (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) :
    IsSelfAdjoint (matrixOperator M) :=
  fullOperator_isSelfAdjoint _ (hM.isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)))

theorem operatorSpectrum_matrixOperator (M : Matrix (Fin n) (Fin n) ℂ) :
    operatorSpectrum (matrixOperator M) = spectrum ℝ M := by
  rw [matrixOperator, operatorSpectrum_fullOperator]
  ext r
  calc
    r ∈ spectrum ℝ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M) ↔
        (r : ℂ) ∈ spectrum ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M) :=
      (spectrum.algebraMap_mem_iff ℂ).symm
    _ ↔ (r : ℂ) ∈ spectrum ℂ M := by
      rw [AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))]
    _ ↔ r ∈ spectrum ℝ M := spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := M) (r := r)

theorem matrixOperator_add (M V : Matrix (Fin n) (Fin n) ℂ) :
    boundedPerturbation (matrixOperator M)
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) V) = matrixOperator (M + V) := by
  rw [matrixOperator, matrixOperator, map_add, fullOperator_add]

theorem matrixOperator_proj_eq (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (P : PVM (EuclideanSpace ℂ (Fin n))) (hP : P.Represents (matrixOperator M))
    (S : Set ℝ) (hS : MeasurableSet S) :
    P.proj S = (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (Proof.spectralProjection M hM S) := by
  classical
  have heq : (P.proj S).toLinearMap =
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
        (Proof.spectralProjection M hM S)).toLinearMap := by
    apply hM.eigenvectorBasis.toBasis.ext
    intro j
    have heigen : matrixOperator M ⟨hM.eigenvectorBasis j, Submodule.mem_top⟩ =
        (hM.eigenvalues j : ℂ) • hM.eigenvectorBasis j := by
      change Matrix.toEuclideanLin M (hM.eigenvectorBasis j) = _
      exact toEuclideanLin_eigenvectorBasis hM j
    have hleft := PVM.Represents.proj_apply_of_eigenvalue P (matrixOperator M)
      (matrixOperator_isSelfAdjoint M hM) hP
      ⟨hM.eigenvectorBasis j, Submodule.mem_top⟩ (hM.eigenvalues j) heigen S hS
    exact hleft.trans (Proof.spectralProjection_eigenvector M hM S j).symm
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) => T x) heq

/-- An isometric matrix block has the matrix spectral projection in every ambient PVM. -/
theorem proj_apply_isometric_matrix_block {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (e : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] H)
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (P : PVM H) (hP : P.Represents A)
    (hdom : ∀ x, e x ∈ A.domain)
    (hinter : ∀ x, A ⟨e x, hdom x⟩ = e ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M x))
    (S : Set ℝ) (hS : MeasurableSet S) (x : EuclideanSpace ℂ (Fin n)) :
    P.proj S (e x) = e ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (Proof.spectralProjection M hM S) x) := by
  classical
  have heq : (P.proj S).toLinearMap.comp e.toLinearMap =
      e.toLinearMap.comp ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (Proof.spectralProjection M hM S)).toLinearMap := by
    apply hM.eigenvectorBasis.toBasis.ext
    intro j
    have heigen : A ⟨e (hM.eigenvectorBasis j), hdom _⟩ =
        (hM.eigenvalues j : ℂ) • e (hM.eigenvectorBasis j) := by
      rw [hinter]
      change e (Matrix.toEuclideanLin M (hM.eigenvectorBasis j)) = _
      rw [toEuclideanLin_eigenvectorBasis, map_smul]
    have hh := PVM.Represents.proj_apply_of_eigenvalue P A hA hP
      ⟨e (hM.eigenvectorBasis j), hdom _⟩ (hM.eigenvalues j) heigen S hS
    change P.proj S (e (hM.eigenvectorBasis j)) =
      e ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (Proof.spectralProjection M hM S) (hM.eigenvectorBasis j))
    rw [hh]
    change (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) • e (hM.eigenvectorBasis j) =
      e (Matrix.toEuclideanLin (Proof.spectralProjection M hM S) (hM.eigenvectorBasis j))
    rw [Proof.spectralProjection_eigenvector, map_smul]
  exact congrArg (fun T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H => T x) heq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite orthonormal basis identifies the entire operator star algebra with matrices. -/
noncomputable def finiteMatrixEquiv (b : OrthonormalBasis (Fin n) ℂ H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  b.repr.conjStarAlgEquiv.trans (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm

theorem finiteMatrixEquiv_apply (b : OrthonormalBasis (Fin n) ℂ H)
    (T : H →L[ℂ] H) (x : H) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (finiteMatrixEquiv b T) (b.repr x) = b.repr (T x) := by
  simp [finiteMatrixEquiv, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

theorem finiteMatrixEquiv_norm (b : OrthonormalBasis (Fin n) ℂ H) (T : H →L[ℂ] H) :
    ‖finiteMatrixEquiv b T‖ = ‖T‖ := StarAlgEquiv.norm_map (finiteMatrixEquiv b) T

theorem finiteMatrixEquiv_isHermitian (b : OrthonormalBasis (Fin n) ℂ H)
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) : (finiteMatrixEquiv b T).IsHermitian :=
  (hT.map (finiteMatrixEquiv b)).isHermitian

end Proof.Operator
