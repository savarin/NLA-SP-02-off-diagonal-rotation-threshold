module

public import Proof.OperatorMatrix
import Mathlib.Tactic

set_option linter.style.header false

/-! The scaled endpoint example as a partial self-adjoint operator, for every representing PVM pair. -/

@[expose] public section

namespace Proof.Operator

open Matrix
open scoped Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem measurableSet_openNeighborhood (S : Set ℝ) (r : ℝ) :
    MeasurableSet (Proof.openNeighborhood S r) := by
  have he : Proof.openNeighborhood S r = ⋃ s ∈ S, Metric.ball s r := by
    ext x
    simp [Proof.openNeighborhood, Real.dist_eq]
  rw [he]
  exact (isOpen_iUnion fun s => isOpen_iUnion fun _ => Metric.isOpen_ball).measurableSet

theorem off_diagonal_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (S T : Set ℝ),
      IsSelfAdjoint A ∧ IsSelfAdjoint V ∧ S.Nonempty ∧ T.Nonempty ∧ IsClosed S ∧ IsClosed T ∧
      operatorSpectrum A = S ∪ T ∧ (∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|) ∧
      ‖V‖ = (Real.sqrt 3 / 2) * d ∧
      (∃ P Q : PVM (EuclideanSpace ℂ (Fin 2)),
        P.Represents A ∧ Q.Represents (boundedPerturbation A V)) ∧
      (∀ P Q : PVM (EuclideanSpace ℂ (Fin 2)), P.Represents A →
        Q.Represents (boundedPerturbation A V) →
        P.proj S * V * P.proj S = 0 ∧
        (1 - P.proj S) * V * (1 - P.proj S) = 0 ∧
        Q.proj (Proof.openNeighborhood S (d / 2)) = 0 ∧
        ‖P.proj S - Q.proj (Proof.openNeighborhood S (d / 2))‖ = 1) := by
  obtain ⟨hM, hW, hspec, hsep, hoff0, hoff1, hnorm, hzero, hangle⟩ :=
    Proof.off_diagonal_threshold_sharp d hd
  let M := Proof.sharpA d
  let W := Proof.sharpV d
  let S : Set ℝ := {0}
  let T : Set ℝ := {d}
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
  have hA := matrixOperator_isSelfAdjoint M hM
  have hV : IsSelfAdjoint (L W) := hW.isSelfAdjoint.map L
  refine ⟨matrixOperator M, L W, S, T, hA, hV, Set.singleton_nonempty _,
    Set.singleton_nonempty _, isClosed_singleton, isClosed_singleton, ?_, hsep, ?_, ?_, ?_⟩
  · rw [operatorSpectrum_matrixOperator, hM.spectrum_real_eq_range_eigenvalues, hspec]
  · rw [Matrix.l2_opNorm_toEuclideanCLM, hnorm]
  · exact boundedPerturbation_spectral_representations (matrixOperator M) hA (L W) hV
  · intro P Q hP hQ
    have hQ' : Q.Represents (matrixOperator (M + W)) := by rwa [matrixOperator_add] at hQ
    rw [matrixOperator_proj_eq M hM P hP S isClosed_singleton.measurableSet,
      matrixOperator_proj_eq (M + W) (hM.add hW) Q hQ'
        (Proof.openNeighborhood S (d / 2)) (measurableSet_openNeighborhood S _)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change L (Proof.spectralProjection M hM S) * L W * L (Proof.spectralProjection M hM S) = 0
      rw [← map_mul, ← map_mul, hoff0, map_zero]
    · change (1 - L (Proof.spectralProjection M hM S)) * L W *
        (1 - L (Proof.spectralProjection M hM S)) = 0
      rw [← map_one L, ← map_sub, ← map_mul, ← map_mul, hoff1, map_zero]
    · rw [hzero, map_zero]
    · rw [← map_sub L, Matrix.l2_opNorm_toEuclideanCLM]
      exact hangle

end Proof.Operator
