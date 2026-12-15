module

public import Proof.SpectralGram
public import Proof.SingleGroupGram
import Mathlib.Tactic

set_option linter.style.header false

/-! Expand the actual norm bounds into old eigenbasis Gram rows. -/

@[expose] public section

namespace Proof

open scoped Classical

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] {n : ℕ}

noncomputable def spectralRowGram (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (z : I → EuclideanSpace ℂ (Fin n)) (j : Fin n) : Matrix I I ℝ :=
  realGram (fun i => inner ℂ (hA.eigenvectorBasis j) (z i))

open scoped Classical in
abbrev OldIndex (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (S : Set ℝ) :=
  {j : Fin n // hA.eigenvalues j ∈ S}

noncomputable instance (priority := 2000) oldIndexFintype
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (S : Set ℝ) :
    Fintype (OldIndex A hA S) := Fintype.ofFinite _

theorem sum_spectralRowGram (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (z : I → EuclideanSpace ℂ (Fin n)) :
    (∑ j : OldIndex A hA S, spectralRowGram A hA z j) =
      realGram (fun i => toEuclideanLin (spectralProjection A hA S) (z i)) := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j => hA.eigenvalues j ∈ S))
    (by simp) (spectralRowGram A hA z), Finset.sum_filter]
  rw [← realGram_sum_coeff hA.eigenvectorBasis
    (fun i => toEuclideanLin (spectralProjection A hA S) (z i))]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : hA.eigenvalues j ∈ S
  · ext i k
    simp [spectralRowGram, realGram, inner_spectralProjection, hj]
  · ext i k
    simp [spectralRowGram, realGram, inner_spectralProjection, hj]

/-- The old-row eigenvector equation used in Section 4. -/
theorem inner_perturbation_eigenfamily (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (z : I → EuclideanSpace ℂ (Fin n)) (μ : I → ℝ)
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = (μ i : ℂ) • z i) (j : Fin n) (i : I) :
    inner ℂ (hA.eigenvectorBasis j) (toEuclideanLin V (z i)) =
      ((μ i - hA.eigenvalues j : ℝ) : ℂ) * inner ℂ (hA.eigenvectorBasis j) (z i) := by
  have h := congrArg (inner ℂ (hA.eigenvectorBasis j)) (heig i)
  rw [map_add, LinearMap.add_apply, inner_add_right, inner_eigen, inner_smul_right] at h
  push_cast
  linear_combination h

theorem spectralRowGram_perturbation (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (z : I → EuclideanSpace ℂ (Fin n)) (μ : I → ℝ)
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = (μ i : ℂ) • z i) (j : Fin n) :
    spectralRowGram A hA (fun i => toEuclideanLin V (z i)) j =
      (fun i k => (μ i - hA.eigenvalues j) * (μ k - hA.eigenvalues j)) ⊙
        spectralRowGram A hA z j := by
  unfold spectralRowGram
  simp_rw [inner_perturbation_eigenfamily A V hA z μ heig]
  exact realGram_real_smul _ _

/-- The first and second source inequalities, now in precisely the kernel-pairing row form. -/
theorem spectral_rows_two_bounds (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (hV : ‖V‖ ^ 2 ≤ 3 / 4) (g : GroupParameters) (c : ℝ) (u : I → ℝ)
    (z : I → EuclideanSpace ℂ (Fin n))
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = ((c + g.a * u i : ℝ) : ℂ) • z i) :
    ((3 / 4 : ℝ) • (∑ j : OldIndex A hA Sᶜ, spectralRowGram A hA z j) -
      ∑ j : OldIndex A hA S, g.energyKernel u (c - hA.eigenvalues j) ⊙
        spectralRowGram A hA z j).PosSemidef ∧
    ((3 / 4 : ℝ) • (∑ j : OldIndex A hA S, spectralRowGram A hA z j) -
      ∑ j : OldIndex A hA Sᶜ, g.energyKernel u (c - hA.eigenvalues j) ⊙
        spectralRowGram A hA z j).PosSemidef := by
  classical
  have h := spectralProjection_two_gram_bounds A V hA S h₀ h₁ (3 / 4) hV z
  have hrow (j : Fin n) : g.energyKernel u (c - hA.eigenvalues j) ⊙
      spectralRowGram A hA z j =
        spectralRowGram A hA (fun i => toEuclideanLin V (z i)) j := by
    rw [spectralRowGram_perturbation A V hA z (fun i => c + g.a * u i) heig]
    congr 1
    ext i k
    dsimp [GroupParameters.energyKernel]
    ring
  simp_rw [hrow]
  have hs₀ : (∑ j : OldIndex A hA Sᶜ, spectralRowGram A hA z j) =
      realGram (fun i => z i - toEuclideanLin (spectralProjection A hA S) (z i)) := by
    simpa [spectralProjection_compl, map_sub, map_one, LinearMap.sub_apply] using
      sum_spectralRowGram A hA Sᶜ z
  have hs₃ : (∑ j : OldIndex A hA Sᶜ,
      spectralRowGram A hA (fun i => toEuclideanLin V (z i)) j) =
      realGram (fun i => toEuclideanLin V (z i) -
        toEuclideanLin (spectralProjection A hA S) (toEuclideanLin V (z i))) := by
    simpa [spectralProjection_compl, map_sub, map_one, LinearMap.sub_apply] using
      sum_spectralRowGram A hA Sᶜ (fun i => toEuclideanLin V (z i))
  rw [hs₀, hs₃, sum_spectralRowGram A hA S z,
    sum_spectralRowGram A hA S (fun i => toEuclideanLin V (z i))]
  exact h

end Proof
