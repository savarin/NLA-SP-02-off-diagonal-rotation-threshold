module

public import Proof.OperatorCompressionLabels
import Mathlib.Tactic

set_option linter.style.header false

/-! The universal matrix constant bounds every finite reducing compression on the full Hilbert space. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev MatrixSeparationBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
    (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
    ‖Proof.spectralProjection A hA I * Proof.spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l

/-- Neither dimension nor the finite set of test vectors changes the constant. -/
theorem compression_window_bound (C : ℝ) (hC : 1 ≤ C) (hsepC : MatrixSeparationBound C)
    (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (S T : Set ℝ)
    (hpre : f ⁻¹' S = S) (hcover : ∀ t, f t ∈ S ∪ T)
    (hS : (finiteOldLabel f S).Nonempty) (hT : (finiteOldLabel f T).Nonempty)
    (d : ℝ) (hd : 0 < d) (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|)
    (hoff0 : P.proj S * V * P.proj S = 0)
    (hoff1 : (1 - P.proj S) * V * (1 - P.proj S) = 0)
    (hsmall : ‖V‖ < (Real.sqrt 3 / 2) * d)
    (Pa Pb : PVM E) (hPa : Pa.Represents (fullOperator (realSimpleIntegral P f)))
    (hPb : Pb.Represents (fullOperator (finitePerturbation P f F V))) :
    ‖P.proj S - Pb.proj (Proof.openNeighborhood (finiteOldLabel f S : Set ℝ) (d / 2))‖ ≤
      Proof.uniformTheta C := by
  let U := reducingSpace P f F
  let b := stdOrthonormalBasis ℂ U
  let W := reducingProjection P f F * V * reducingProjection P f F
  have hAn := realSimpleIntegral_isSelfAdjoint P f
  have hAnInv := realSimpleIntegral_preserves_reducingSpace P f F
  have hWsa : IsSelfAdjoint W := hV.conjugate_self (reducingProjection_isSelfAdjoint P f F)
  have hWInv : ∀ x ∈ U, W x ∈ U := fun x _ => compression_preserves_reducingSpace P f F V x
  have hOld := finiteOldLabel_projection P f S hpre Pa hPa
  have hComm := proj_commute_reducingProjection P f F S hpre
  have hCompComm : (1 - P.proj S) * reducingProjection P f F =
      reducingProjection P f F * (1 - P.proj S) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hComm]
  have h0 : Pa.proj (finiteOldLabel f S : Set ℝ) * W * Pa.proj (finiteOldLabel f S : Set ℝ) = 0 := by
    rw [hOld]
    exact compressed_diagonal_eq_zero (P.proj S) V (reducingProjection P f F) hComm hoff0
  have h1 : (1 - Pa.proj (finiteOldLabel f S : Set ℝ)) * W *
      (1 - Pa.proj (finiteOldLabel f S : Set ℝ)) = 0 := by
    rw [hOld]
    exact compressed_diagonal_eq_zero (1 - P.proj S) V (reducingProjection P f F) hCompComm hoff1
  have hWnorm : ‖W‖ ≤ ‖V‖ := compression_norm_le P f F V
  have hSpec : ∀ j, (finiteMatrixEquiv_isHermitian b
      (restriction U (realSimpleIntegral P f) hAnInv)
      (restriction_isSelfAdjoint U _ hAnInv hAn)).eigenvalues j ∈
      (finiteOldLabel f S : Set ℝ) ∪ (finiteOldLabel f T : Set ℝ) := by
    intro j
    exact finiteOldLabel_cover f S T hcover _ (block_eigenvalue_mem_range P f F b j)
  have hGap : ∀ s ∈ (finiteOldLabel f S : Set ℝ), ∀ t ∈ (finiteOldLabel f T : Set ℝ),
      d ≤ |s - t| := by
    intro s hs t ht
    exact hsep s ((mem_finiteOldLabel f S s).mp hs).2 t ((mem_finiteOldLabel f T t).mp ht).2
  obtain ⟨hInv, hBlock⟩ := finite_block_projection_bound C hC hsepC U b
    (realSimpleIntegral P f) W hAnInv hWInv hAn hWsa Pa Pb hPa hPb
    (finiteOldLabel f S : Set ℝ) (finiteOldLabel f T : Set ℝ) hS hT
    (finiteOldLabel f S).finite_toSet (finiteOldLabel f T).finite_toSet hSpec d hd hGap h0 h1
    (hWnorm.trans_lt hsmall)
  have hZero := compression_complement_projection_zero P f F V hV S T hcover d hd hsep Pa Pb hPa hPb
  have hh := norm_le_of_reducing_block U _ hInv (Proof.uniformTheta C)
    (Proof.uniformTheta_bounds C hC).1 hBlock hZero
  rwa [hOld] at hh

end Proof.Operator
