module

public import Proof.OperatorMatrix
public import Proof.OperatorSimpleSpectrum
import Mathlib.Tactic

set_option linter.style.header false

/-! Operator restrictions and isometric matrix coordinates on finite reducing subspaces. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def restriction (U : Submodule ℂ E) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) : U →L[ℂ] U := T.restrict hT

@[simp] theorem restriction_apply (U : Submodule ℂ E) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (x : U) : (restriction U T hT x : E) = T x := rfl

theorem restriction_isSelfAdjoint (U : Submodule ℂ E) [CompleteSpace U]
    (T : E →L[ℂ] E) (hT : ∀ x ∈ U, T x ∈ U) (hsa : IsSelfAdjoint T) :
    IsSelfAdjoint (restriction U T hT) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  exact hsa.isSymmetric (x : E) (y : E)

theorem restriction_norm_le (U : Submodule ℂ E) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) : ‖restriction U T hT‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact T.le_opNorm x

noncomputable def blockEmbedding {n : ℕ} (U : Submodule ℂ E)
    (b : OrthonormalBasis (Fin n) ℂ U) : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] E :=
  U.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry

theorem blockEmbedding_intertwines {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (x : EuclideanSpace ℂ (Fin n)) :
    T (blockEmbedding U b x) = blockEmbedding U b
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
        (finiteMatrixEquiv b (restriction U T hT)) x) := by
  have hh := finiteMatrixEquiv_apply b (restriction U T hT) (b.repr.symm x)
  simp only [LinearIsometryEquiv.apply_symm_apply] at hh
  have he := congrArg (fun y => ((b.repr.symm y : U) : E)) hh
  change T (b.repr.symm x : U) =
    ((b.repr.symm ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
      (finiteMatrixEquiv b (restriction U T hT)) x) : U) : E)
  simpa only [LinearIsometryEquiv.symm_apply_apply, restriction_apply] using he.symm

theorem block_spectralProjection_apply {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hsa : IsSelfAdjoint T)
    (P : PVM E) (hP : P.Represents (fullOperator T))
    (S : Set ℝ) (hS : MeasurableSet S) (x : EuclideanSpace ℂ (Fin n)) :
    P.proj S (blockEmbedding U b x) = blockEmbedding U b
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
        (Proof.spectralProjection (finiteMatrixEquiv b (restriction U T hT))
          (finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U T hT hsa)) S) x) := by
  exact proj_apply_isometric_matrix_block _ _ (blockEmbedding U b) (fullOperator T)
    (fullOperator_isSelfAdjoint T hsa) P hP (fun _ => Submodule.mem_top)
    (blockEmbedding_intertwines U b T hT) S hS x

@[simp] theorem blockEmbedding_apply_repr {n : ℕ} (U : Submodule ℂ E)
    (b : OrthonormalBasis (Fin n) ℂ U) (x : U) : blockEmbedding U b (b.repr x) = (x : E) := by
  change ((b.repr.symm (b.repr x) : U) : E) = (x : E)
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem block_spectralProjection_preserves {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hsa : IsSelfAdjoint T)
    (P : PVM E) (hP : P.Represents (fullOperator T)) (S : Set ℝ) (hS : MeasurableSet S) :
    ∀ x ∈ U, P.proj S x ∈ U := by
  intro x hx
  have hh := block_spectralProjection_apply U b T hT hsa P hP S hS (b.repr ⟨x, hx⟩)
  rw [blockEmbedding_apply_repr] at hh
  rw [hh]
  exact Subtype.coe_prop _

/-- Spectral projection in a finite block has exactly the matrix coordinates of that block. -/
theorem block_spectralProjection_model {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hsa : IsSelfAdjoint T)
    (P : PVM E) (hP : P.Represents (fullOperator T)) (S : Set ℝ) (hS : MeasurableSet S)
    (hInv : ∀ x ∈ U, P.proj S x ∈ U) :
    finiteMatrixEquiv b (restriction U (P.proj S) hInv) =
      Proof.spectralProjection (finiteMatrixEquiv b (restriction U T hT))
        (finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U T hT hsa)) S := by
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).injective
  apply ContinuousLinearMap.ext
  intro x
  apply (blockEmbedding U b).injective
  calc
    _ = P.proj S (blockEmbedding U b x) :=
      (blockEmbedding_intertwines U b (P.proj S) hInv x).symm
    _ = _ := block_spectralProjection_apply U b T hT hsa P hP S hS x

theorem restriction_add (U : Submodule ℂ E) (T S : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hS : ∀ x ∈ U, S x ∈ U) :
    restriction U (T + S) (fun x hx => U.add_mem (hT x hx) (hS x hx)) =
      restriction U T hT + restriction U S hS := by ext x; rfl

theorem restriction_sub (U : Submodule ℂ E) (T S : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hS : ∀ x ∈ U, S x ∈ U) :
    restriction U (T - S) (fun x hx => U.sub_mem (hT x hx) (hS x hx)) =
      restriction U T hT - restriction U S hS := by ext x; rfl

theorem restriction_mul (U : Submodule ℂ E) (T S : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hS : ∀ x ∈ U, S x ∈ U) :
    restriction U (T * S) (fun x hx => hT (S x) (hS x hx)) =
      restriction U T hT * restriction U S hS := by ext x; rfl

end Proof.Operator
