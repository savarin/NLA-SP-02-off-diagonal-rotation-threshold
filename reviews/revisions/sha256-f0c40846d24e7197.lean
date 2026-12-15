module

public import Proof.OperatorRestriction
public import Proof.OperatorSelector
public import Proof.UniformFiniteCover
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite reducing blocks and the ambient norm estimate. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem norm_le_of_reducing_block (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (T : E →L[ℂ] E) (hT : ∀ x ∈ U, T x ∈ U) (θ : ℝ) (hθ : 0 ≤ θ)
    (hblock : ‖restriction U T hT‖ ≤ θ) (hzero : T * (1 - U.starProjection) = 0) :
    ‖T‖ ≤ θ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hθ
  intro x
  have he : T x = T (U.starProjection x) := by
    have hh := congrArg (fun S : E →L[ℂ] E => S x) hzero
    simpa only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub,
      zero_apply, sub_eq_zero] using hh
  rw [he]
  let y : U := ⟨U.starProjection x, U.starProjection_apply_mem x⟩
  calc
    ‖T (U.starProjection x)‖ = ‖restriction U T hT y‖ := rfl
    _ ≤ ‖restriction U T hT‖ * ‖y‖ := (restriction U T hT).le_opNorm y
    _ ≤ θ * ‖x‖ := mul_le_mul hblock (U.norm_starProjection_apply_le x) (norm_nonneg _) hθ

/-- The matrix model of the unperturbed reducing block retains the finite old labels. -/
theorem block_eigenvalue_mem_range {n : ℕ} (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (b : OrthonormalBasis (Fin n) ℂ (reducingSpace P f F)) (j : Fin n) :
    (finiteMatrixEquiv_isHermitian b
      (restriction (reducingSpace P f F) (realSimpleIntegral P f)
        (realSimpleIntegral_preserves_reducingSpace P f F))
      (restriction_isSelfAdjoint _ _ _ (realSimpleIntegral_isSelfAdjoint P f))).eigenvalues j
      ∈ f.range := by
  let U := reducingSpace P f F
  let hInv := realSimpleIntegral_preserves_reducingSpace P f F
  let M := finiteMatrixEquiv b (restriction U (realSimpleIntegral P f) hInv)
  have hM : M.IsHermitian := finiteMatrixEquiv_isHermitian b _
    (restriction_isSelfAdjoint U _ hInv (realSimpleIntegral_isSelfAdjoint P f))
  let e := blockEmbedding U b
  have hx : e (hM.eigenvectorBasis j) ≠ 0 := by
    intro h
    have hh : hM.eigenvectorBasis j = 0 := e.injective (by simpa using h)
    have hn := hM.eigenvectorBasis.orthonormal.1 j
    rw [hh] at hn
    simp at hn
  have he : realSimpleIntegral P f (e (hM.eigenvectorBasis j)) =
      (hM.eigenvalues j : ℂ) • e (hM.eigenvectorBasis j) := by
    rw [blockEmbedding_intertwines U b _ hInv]
    change e (Matrix.toEuclideanLin M (hM.eigenvectorBasis j)) = _
    rw [Proof.toEuclideanLin_eigenvectorBasis, map_smul]
  exact realSimpleIntegral_eigenvalue_mem_range P f _ hx _ he

/-- The universal matrix bound transfers to a finite reducing block of ambient operators. -/
theorem finite_block_projection_bound {n : ℕ} (C : ℝ) (hC : 1 ≤ C)
    (hsepC : ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
      (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
      ‖Proof.spectralProjection A hA I * Proof.spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l)
    (U : Submodule ℂ E) [CompleteSpace U] (b : OrthonormalBasis (Fin n) ℂ U)
    (T W : E →L[ℂ] E) (hT : ∀ x ∈ U, T x ∈ U) (hW : ∀ x ∈ U, W x ∈ U)
    (hTsa : IsSelfAdjoint T) (hWsa : IsSelfAdjoint W)
    (Pa Pb : PVM E) (hPa : Pa.Represents (fullOperator T))
    (hPb : Pb.Represents (fullOperator (T + W)))
    (S R : Set ℝ) (hS : S.Nonempty) (hR : R.Nonempty) (hfS : S.Finite) (hfR : R.Finite)
    (hspec : ∀ j, (finiteMatrixEquiv_isHermitian b (restriction U T hT)
      (restriction_isSelfAdjoint U T hT hTsa)).eigenvalues j ∈ S ∪ R)
    (d : ℝ) (hd : 0 < d) (hsep : ∀ s ∈ S, ∀ t ∈ R, d ≤ |s - t|)
    (hoff0 : Pa.proj S * W * Pa.proj S = 0)
    (hoff1 : (1 - Pa.proj S) * W * (1 - Pa.proj S) = 0)
    (hsmall : ‖W‖ < (Real.sqrt 3 / 2) * d) :
    ∃ hInv : ∀ x ∈ U, (Pa.proj S - Pb.proj (Proof.openNeighborhood S (d / 2))) x ∈ U,
      ‖restriction U (Pa.proj S - Pb.proj (Proof.openNeighborhood S (d / 2))) hInv‖ ≤
        Proof.uniformTheta C := by
  let rT := restriction U T hT
  let rW := restriction U W hW
  let hSum := fun x hx => U.add_mem (hT x hx) (hW x hx)
  let pInv := block_spectralProjection_preserves U b T hT hTsa Pa hPa S hfS.measurableSet
  let qInv := block_spectralProjection_preserves U b (T + W) hSum (hTsa.add hWsa) Pb hPb
    (Proof.openNeighborhood S (d / 2)) (measurableSet_openNeighborhood S _)
  let rP := restriction U (Pa.proj S) pInv
  let rQ := restriction U (Pb.proj (Proof.openNeighborhood S (d / 2))) qInv
  let M := finiteMatrixEquiv b rT
  let N := finiteMatrixEquiv b rW
  have hM : M.IsHermitian := finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U T hT hTsa)
  have hN : N.IsHermitian := finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U W hW hWsa)
  have hP : finiteMatrixEquiv b rP = Proof.spectralProjection M hM S :=
    block_spectralProjection_model U b T hT hTsa Pa hPa S hfS.measurableSet pInv
  have hQ : finiteMatrixEquiv b rQ = Proof.spectralProjection (M + N) (hM.add hN)
      (Proof.openNeighborhood S (d / 2)) := by
    have hh := block_spectralProjection_model U b (T + W) hSum (hTsa.add hWsa) Pb hPb
      (Proof.openNeighborhood S (d / 2)) (measurableSet_openNeighborhood S _) qInv
    have hadd : restriction U (T + W) hSum = rT + rW := restriction_add U T W hT hW
    have hmat : finiteMatrixEquiv b (restriction U (T + W) hSum) = M + N := by
      rw [hadd, map_add]
    exact hh.trans (Proof.spectralProjection_congr _ _ _ (hM.add hN) hmat _)
  have hr0 : rP * rW * rP = 0 := by
    ext x
    change (Pa.proj S * W * Pa.proj S) (x : E) = 0
    rw [hoff0, zero_apply]
  have hr1 : (1 - rP) * rW * (1 - rP) = 0 := by
    ext x
    change ((1 - Pa.proj S) * W * (1 - Pa.proj S)) (x : E) = 0
    rw [hoff1, zero_apply]
  have hm0 : Proof.spectralProjection M hM S * N * Proof.spectralProjection M hM S = 0 := by
    simpa only [map_mul, map_zero, hP] using congrArg (finiteMatrixEquiv b) hr0
  have hm1 : (1 - Proof.spectralProjection M hM S) * N *
      (1 - Proof.spectralProjection M hM S) = 0 := by
    simpa only [map_mul, map_sub, map_one, map_zero, hP] using congrArg (finiteMatrixEquiv b) hr1
  have hNnorm : ‖N‖ ≤ ‖W‖ := (finiteMatrixEquiv_norm b rW).le.trans (restriction_norm_le U W hW)
  have hbound := Proof.uniform_bound_of_finite_spectral_cover C hC hsepC n M N hM hN S R
    hS hR hfS hfR hspec d hd hsep hm0 hm1 (hNnorm.trans_lt hsmall)
  let hInv := fun x hx => U.sub_mem (pInv x hx) (qInv x hx)
  refine ⟨hInv, ?_⟩
  have he : restriction U (Pa.proj S - Pb.proj (Proof.openNeighborhood S (d / 2))) hInv = rP - rQ :=
    restriction_sub U _ _ pInv qInv
  rw [he, ← finiteMatrixEquiv_norm b, map_sub, hP, hQ]
  exact hbound

/-- The ambient zero blocks remain zero in orthonormal matrix coordinates. -/
theorem block_offDiagonal_matrix {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T W : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hW : ∀ x ∈ U, W x ∈ U) (hTsa : IsSelfAdjoint T)
    (Pa : PVM E) (hPa : Pa.Represents (fullOperator T)) (S : Set ℝ) (hS : MeasurableSet S)
    (hoff0 : Pa.proj S * W * Pa.proj S = 0)
    (hoff1 : (1 - Pa.proj S) * W * (1 - Pa.proj S) = 0) :
    let M := finiteMatrixEquiv b (restriction U T hT)
    let N := finiteMatrixEquiv b (restriction U W hW)
    let hM := finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U T hT hTsa)
    Proof.spectralProjection M hM S * N * Proof.spectralProjection M hM S = 0 ∧
      (1 - Proof.spectralProjection M hM S) * N * (1 - Proof.spectralProjection M hM S) = 0 := by
  let pInv := block_spectralProjection_preserves U b T hT hTsa Pa hPa S hS
  let rP := restriction U (Pa.proj S) pInv
  let rW := restriction U W hW
  have hP : finiteMatrixEquiv b rP = Proof.spectralProjection
      (finiteMatrixEquiv b (restriction U T hT))
      (finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U T hT hTsa)) S :=
    block_spectralProjection_model U b T hT hTsa Pa hPa S hS pInv
  have hr0 : rP * rW * rP = 0 := by
    ext x
    change (Pa.proj S * W * Pa.proj S) (x : E) = 0
    rw [hoff0, zero_apply]
  have hr1 : (1 - rP) * rW * (1 - rP) = 0 := by
    ext x
    change ((1 - Pa.proj S) * W * (1 - Pa.proj S)) (x : E) = 0
    rw [hoff1, zero_apply]
  constructor
  · simpa only [map_mul, map_zero, hP] using congrArg (finiteMatrixEquiv b) hr0
  · simpa only [map_mul, map_sub, map_one, map_zero, hP] using congrArg (finiteMatrixEquiv b) hr1

theorem block_sum_intertwines {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T W : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hW : ∀ x ∈ U, W x ∈ U)
    (x : EuclideanSpace ℂ (Fin n)) :
    (T + W) (blockEmbedding U b x) = blockEmbedding U b
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
        (finiteMatrixEquiv b (restriction U T hT) + finiteMatrixEquiv b (restriction U W hW)) x) := by
  simp only [map_add, add_apply]
  rw [← blockEmbedding_intertwines U b T hT, ← blockEmbedding_intertwines U b W hW]

end Proof.Operator
