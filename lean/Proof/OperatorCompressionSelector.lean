module

public import Proof.OperatorBlockSelector
import Mathlib.Tactic

set_option linter.style.header false

/-! The common selector equals each compression's finite-window projection on the whole space. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem compressed_old_blocks (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (S : Set ℝ) (hpre : f ⁻¹' S = S)
    (hoff0 : P.proj S * V * P.proj S = 0)
    (hoff1 : (1 - P.proj S) * V * (1 - P.proj S) = 0)
    (Pa : PVM E) (hPa : Pa.Represents (fullOperator (realSimpleIntegral P f))) :
    let W := reducingProjection P f F * V * reducingProjection P f F
    let Q := Pa.proj (finiteOldLabel f S : Set ℝ)
    Q * W * Q = 0 ∧ (1 - Q) * W * (1 - Q) = 0 := by
  have hOld := finiteOldLabel_projection P f S hpre Pa hPa
  have hComm := proj_commute_reducingProjection P f F S hpre
  have hCompComm : (1 - P.proj S) * reducingProjection P f F =
      reducingProjection P f F * (1 - P.proj S) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hComm]
  simp only [hOld]
  exact ⟨compressed_diagonal_eq_zero (P.proj S) V (reducingProjection P f F) hComm hoff0,
    compressed_diagonal_eq_zero (1 - P.proj S) V (reducingProjection P f F) hCompComm hoff1⟩

theorem compression_selector_eq (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (S T : Set ℝ) (hS : S.Nonempty)
    (hpre : f ⁻¹' S = S) (hcover : ∀ t, f t ∈ S ∪ T)
    (d δ : ℝ) (hd : 0 < d) (hδ0 : 0 ≤ δ) (hδ : δ < d / 2)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|) (hquad : ‖V‖ ^ 2 ≤ δ * (d + δ))
    (hoff0 : P.proj S * V * P.proj S = 0)
    (hoff1 : (1 - P.proj S) * V * (1 - P.proj S) = 0)
    (Pa Pb : PVM E) (hPa : Pa.Represents (fullOperator (realSimpleIntegral P f)))
    (hPb : Pb.Represents (fullOperator (finitePerturbation P f F V))) :
    Pb.integral (windowSelector S d δ) (windowSelector_continuous S d δ).measurable
      ⟨1, windowSelector_norm_le S d δ⟩ =
      Pb.proj (Proof.openNeighborhood (finiteOldLabel f S : Set ℝ) (d / 2)) := by
  let U := reducingSpace P f F
  let b := stdOrthonormalBasis ℂ U
  let W := reducingProjection P f F * V * reducingProjection P f F
  have hAn := realSimpleIntegral_isSelfAdjoint P f
  have hAnInv := realSimpleIntegral_preserves_reducingSpace P f F
  have hWsa : IsSelfAdjoint W := hV.conjugate_self (reducingProjection_isSelfAdjoint P f F)
  have hWInv : ∀ x ∈ U, W x ∈ U := fun x _ => compression_preserves_reducingSpace P f F V x
  have hWnorm : ‖W‖ ≤ ‖V‖ := compression_norm_le P f F V
  obtain ⟨h0, h1⟩ := compressed_old_blocks P f F V S hpre hoff0 hoff1 Pa hPa
  have hSpec : ∀ j, (finiteMatrixEquiv_isHermitian b
      (restriction U (realSimpleIntegral P f) hAnInv)
      (restriction_isSelfAdjoint U _ hAnInv hAn)).eigenvalues j ∈ finiteOldLabel f S ∨
      (finiteMatrixEquiv_isHermitian b (restriction U (realSimpleIntegral P f) hAnInv)
      (restriction_isSelfAdjoint U _ hAnInv hAn)).eigenvalues j ∈ finiteOldLabel f T := by
    intro j
    exact finiteOldLabel_cover f S T hcover _ (block_eigenvalue_mem_range P f F b j)
  have hSubS : (finiteOldLabel f S : Set ℝ) ⊆ S := fun a ha => ((mem_finiteOldLabel f S a).mp ha).2
  have hSubT : (finiteOldLabel f T : Set ℝ) ⊆ T := fun a ha => ((mem_finiteOldLabel f T a).mp ha).2
  apply operator_eq_of_reducing_pieces P f F
  · exact finite_block_selector_eq U b (realSimpleIntegral P f) W hAnInv hWInv hAn hWsa Pa Pb hPa hPb
      S T hS (finiteOldLabel f S) (finiteOldLabel f T) hSubS hSubT hSpec d δ hd hδ0 hδ hsep
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hWnorm |>.trans hquad) h0 h1
  · intro a ha x
    let y := P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)
    have he : fullOperator (finitePerturbation P f F V) ⟨y, Submodule.mem_top⟩ = (a : ℂ) • y :=
      complement_piece_eigenvalue P f F V a ha x
    have hi := integral_apply_of_eigenvalue Pb (fullOperator (finitePerturbation P f F V))
      (fullOperator_isSelfAdjoint _ (finitePerturbation_isSelfAdjoint P f F V hV)) hPb
      ⟨y, Submodule.mem_top⟩ a he (windowSelector S d δ) (windowSelector_continuous S d δ).measurable
      ⟨1, windowSelector_norm_le S d δ⟩
    have hp := PVM.Represents.proj_apply_of_eigenvalue Pb (fullOperator (finitePerturbation P f F V))
      (fullOperator_isSelfAdjoint _ (finitePerturbation_isSelfAdjoint P f F V hV)) hPb
      ⟨y, Submodule.mem_top⟩ a he (Proof.openNeighborhood (finiteOldLabel f S : Set ℝ) (d / 2))
      (measurableSet_openNeighborhood _ _)
    have hloc : (∃ s ∈ (finiteOldLabel f S : Set ℝ), |a - s| ≤ δ) ∨
        ∃ t ∈ (finiteOldLabel f T : Set ℝ), |a - t| ≤ δ := by
      rcases finiteOldLabel_cover f S T hcover a ha with hs | ht
      · exact Or.inl ⟨a, hs, by simpa using hδ0⟩
      · exact Or.inr ⟨a, ht, by simpa using hδ0⟩
    have hsel := windowSelector_on_localized S T (finiteOldLabel f S : Set ℝ)
      (finiteOldLabel f T : Set ℝ) hS hSubS hSubT d δ hδ hsep a hloc
    exact hi.trans ((congrArg (fun z : ℂ => z • y) hsel).trans hp.symm)

end Proof.Operator
