module

public import Proof.SpectralRows
import Mathlib.Tactic

set_option linter.style.header false

/-! The signed Gram identity derived from the actual off-diagonal Hermitian matrices. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

noncomputable def realCrossGram (x y : I → E) : Matrix I I ℝ :=
  fun i j => (inner ℂ (x i) (y j) + inner ℂ (y i) (x j)).re

theorem realCrossGram_eq (x y : I → E) :
    realCrossGram x y = realGram (fun i => x i + y i) - realGram x - realGram y := by
  ext i j
  change (inner ℂ (x i) (y j) + inner ℂ (y i) (x j)).re =
    (inner ℂ (x i + y i) (x j + y j)).re -
      (inner ℂ (x i) (x j)).re - (inner ℂ (y i) (y j)).re
  simp only [inner_add_left, inner_add_right, Complex.add_re]
  ring

theorem spectralProjection_isHermitian (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) : (spectralProjection A hA S).IsHermitian := by
  classical
  apply Matrix.isHermitian_mul_mul_conjTranspose
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro j
  by_cases hj : hA.eigenvalues j ∈ S <;> simp [hj, IsSelfAdjoint]

/-- The anticommutator identity written without the factor two. -/
theorem offDiagonal_projection_sum {R : Type*} [Ring R] (P V : R)
    (h₀ : P * V * P = 0) (h₁ : (1 - P) * V * (1 - P) = 0) :
    P * V + V * P = V := by
  have h : P * V + V * P = V + P * V * P - (1 - P) * V * (1 - P) := by
    noncomm_ring
  rw [h, h₀, h₁]
  simp

/-- Both projected cross terms add to the same perturbation matrix entry. -/
theorem spectralProjection_cross_identity (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (toEuclideanLin (spectralProjection A hA S) x)
        (toEuclideanLin (spectralProjection A hA S) (toEuclideanLin V y)) +
      inner ℂ (toEuclideanLin (spectralProjection A hA S) (toEuclideanLin V x))
        (toEuclideanLin (spectralProjection A hA S) y) = inner ℂ x (toEuclideanLin V y) := by
  have hp := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralProjection_isHermitian A hA S)
  have hv := Matrix.isSymmetric_toEuclideanLin_iff.mpr hV
  rw [hp, spectralProjection_idem, hp, spectralProjection_idem, hv, ← inner_add_right]
  congr 1
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ =>
      toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M y)
    (offDiagonal_projection_sum (spectralProjection A hA S) V h₀ h₁)
  rw [map_add, map_mul, map_mul] at h
  exact h

/-- The selected old rows of the mixed Gram matrix reconstruct the projected mixed family. -/
theorem sum_spectral_cross (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (z w : I → EuclideanSpace ℂ (Fin n)) :
    (∑ j : OldIndex A hA S, realCrossGram
      (fun i => inner ℂ (hA.eigenvectorBasis j) (z i))
      (fun i => inner ℂ (hA.eigenvectorBasis j) (w i))) =
      realCrossGram (fun i => toEuclideanLin (spectralProjection A hA S) (z i))
        (fun i => toEuclideanLin (spectralProjection A hA S) (w i)) := by
  simp_rw [realCrossGram_eq, ← inner_add_right]
  change (∑ j : OldIndex A hA S, (spectralRowGram A hA (fun i => z i + w i) j -
    spectralRowGram A hA z j - spectralRowGram A hA w j)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    sum_spectralRowGram, sum_spectralRowGram, sum_spectralRowGram]
  simp only [map_add]

/-- Multiply the Gram row by the sum of its two eigenvalue displacements. -/
theorem signed_spectral_row (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (z : I → EuclideanSpace ℂ (Fin n)) (μ : I → ℝ)
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = (μ i : ℂ) • z i) (j : Fin n) :
    (fun i k => μ i + μ k - 2 * hA.eigenvalues j) ⊙ spectralRowGram A hA z j =
      realCrossGram (fun i => inner ℂ (hA.eigenvectorBasis j) (z i))
        (fun i => inner ℂ (hA.eigenvectorBasis j) (toEuclideanLin V (z i))) := by
  ext i k
  change (μ i + μ k - 2 * hA.eigenvalues j) *
    (inner ℂ (inner ℂ (hA.eigenvectorBasis j) (z i))
      (inner ℂ (hA.eigenvectorBasis j) (z k))).re = _
  rw [realCrossGram, inner_perturbation_eigenfamily A V hA z μ heig j i,
    inner_perturbation_eigenfamily A V hA z μ heig j k]
  simp only [RCLike.inner_apply', map_mul, map_sub, Complex.conj_ofReal,
    Complex.conj_conj, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_im]
  ring

/-- Equation (third) with no extra Gram-matrix hypothesis. -/
theorem spectral_rows_signed_identity (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (g : GroupParameters) (c : ℝ) (u : I → ℝ) (z : I → EuclideanSpace ℂ (Fin n))
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = ((c + g.a * u i : ℝ) : ℂ) • z i) :
    (∑ j : OldIndex A hA S, g.signedKernel u (c - hA.eigenvalues j) ⊙
      spectralRowGram A hA z j) =
      ∑ j : OldIndex A hA Sᶜ, g.signedKernel u (c - hA.eigenvalues j) ⊙
        spectralRowGram A hA z j := by
  have hrow (j : Fin n) : g.signedKernel u (c - hA.eigenvalues j) ⊙
      spectralRowGram A hA z j = realCrossGram
        (fun i => inner ℂ (hA.eigenvectorBasis j) (z i))
        (fun i => inner ℂ (hA.eigenvectorBasis j) (toEuclideanLin V (z i))) := by
    rw [← signed_spectral_row A V hA z (fun i => c + g.a * u i) heig j]
    congr 1
    ext i k
    dsimp [GroupParameters.signedKernel]
    ring
  simp_rw [hrow]
  rw [sum_spectral_cross A hA S z (fun i => toEuclideanLin V (z i)),
    sum_spectral_cross A hA Sᶜ z (fun i => toEuclideanLin V (z i))]
  have h₀c : spectralProjection A hA Sᶜ * V * spectralProjection A hA Sᶜ = 0 := by
    simpa [spectralProjection_compl] using h₁
  have h₁c : (1 - spectralProjection A hA Sᶜ) * V * (1 - spectralProjection A hA Sᶜ) = 0 := by
    simpa [spectralProjection_compl] using h₀
  ext i k
  change Complex.re (_ + _) = Complex.re (_ + _)
  rw [spectralProjection_cross_identity A V hA hV S h₀ h₁,
    spectralProjection_cross_identity A V hA hV Sᶜ h₀c h₁c]

end Proof
