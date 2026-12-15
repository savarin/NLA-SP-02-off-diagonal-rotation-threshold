module

public import Proof.OperatorCompressionBound
import Mathlib.Tactic

set_option linter.style.header false

/-! A common continuous selector identifies the finite-window projection on a reducing block. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The common selector equals the finite-window projection on the perturbed reducing block. -/
theorem finite_block_selector_eq {n : ℕ} (U : Submodule ℂ E) [CompleteSpace U]
    (b : OrthonormalBasis (Fin n) ℂ U) (T W : E →L[ℂ] E)
    (hT : ∀ x ∈ U, T x ∈ U) (hW : ∀ x ∈ U, W x ∈ U)
    (hTsa : IsSelfAdjoint T) (hWsa : IsSelfAdjoint W)
    (Pa Pb : PVM E) (hPa : Pa.Represents (fullOperator T))
    (hPb : Pb.Represents (fullOperator (T + W)))
    (σ τ : Set ℝ) (hσ : σ.Nonempty) (S R : Finset ℝ)
    (hS : (S : Set ℝ) ⊆ σ) (hR : (R : Set ℝ) ⊆ τ)
    (hspec : ∀ j, (finiteMatrixEquiv_isHermitian b (restriction U T hT)
      (restriction_isSelfAdjoint U T hT hTsa)).eigenvalues j ∈ S ∨
      (finiteMatrixEquiv_isHermitian b (restriction U T hT)
      (restriction_isSelfAdjoint U T hT hTsa)).eigenvalues j ∈ R)
    (d δ : ℝ) (hd : 0 < d) (hδ0 : 0 ≤ δ) (hδ : δ < d / 2)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|)
    (hquad : ‖W‖ ^ 2 ≤ δ * (d + δ))
    (hoff0 : Pa.proj (S : Set ℝ) * W * Pa.proj (S : Set ℝ) = 0)
    (hoff1 : (1 - Pa.proj (S : Set ℝ)) * W * (1 - Pa.proj (S : Set ℝ)) = 0) :
    ∀ x ∈ U, Pb.integral (windowSelector σ d δ) (windowSelector_continuous σ d δ).measurable
      ⟨1, windowSelector_norm_le σ d δ⟩ x = Pb.proj (Proof.openNeighborhood (S : Set ℝ) (d / 2)) x := by
  let M := finiteMatrixEquiv b (restriction U T hT)
  let N := finiteMatrixEquiv b (restriction U W hW)
  have hM : M.IsHermitian := finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U T hT hTsa)
  have hN : N.IsHermitian := finiteMatrixEquiv_isHermitian b _ (restriction_isSelfAdjoint U W hW hWsa)
  obtain ⟨hm0, hm1⟩ := block_offDiagonal_matrix U b T W hT hW hTsa Pa hPa
    (S : Set ℝ) S.finite_toSet.measurableSet hoff0 hoff1
  have hNnorm : ‖N‖ ≤ ‖W‖ := (finiteMatrixEquiv_norm b _).le.trans (restriction_norm_le U W hW)
  have hloc := Proof.offDiagonal_spectral_localization_gap M N hM hN S R hspec d hd
    (fun s hs t ht => hsep s (hS hs) t (hR ht)) hm0 hm1 δ hδ0
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hNnorm |>.trans hquad)
  have hselect : ∀ j, windowSelector σ d δ ((hM.add hN).eigenvalues j) =
      if (hM.add hN).eigenvalues j ∈ Proof.openNeighborhood (S : Set ℝ) (d / 2) then 1 else 0 := by
    intro j
    exact windowSelector_on_localized σ τ (S : Set ℝ) (R : Set ℝ) hσ hS hR d δ hδ hsep _ (hloc j)
  intro x hx
  have hh := integral_eq_proj_on_isometric_matrix_block (M + N) (hM.add hN)
    (blockEmbedding U b) (fullOperator (T + W)) (fullOperator_isSelfAdjoint _ (hTsa.add hWsa))
    Pb hPb (fun _ => Submodule.mem_top) (block_sum_intertwines U b T W hT hW)
    (windowSelector σ d δ) (windowSelector_continuous σ d δ).measurable
    ⟨1, windowSelector_norm_le σ d δ⟩ (Proof.openNeighborhood (S : Set ℝ) (d / 2))
    (measurableSet_openNeighborhood _ _) hselect (b.repr ⟨x, hx⟩)
  simpa only [blockEmbedding_apply_repr] using hh

end Proof.Operator
