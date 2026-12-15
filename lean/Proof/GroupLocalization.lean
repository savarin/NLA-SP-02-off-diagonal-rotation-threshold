module

public import Proof.LocalizationScalar
public import Proof.CanonicalDefect
import Mathlib.Tactic

set_option linter.style.header false

/-! Section 2's strict perturbed group bands and the normalized catalog theorem. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A new eigenvalue within δ<1/2 of a group lies strictly in its canonical band. -/
theorem localized_eigenvalue_in_groupBand (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ u ∈ T, 1 ≤ |s - u|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 < 3 / 4) (δ : ℝ) (hδ : δ < 1 / 2)
    (g : SpectralGroup S T) (j : Fin n) (u : ℝ) (hu : u ∈ groupFiber S T g)
    (hclose : |(hA.add hV).eigenvalues j - u| ≤ δ) :
    (hA.add hV).eigenvalues j ∈ groupBand S T g := by
  let μ := (hA.add hV).eigenvalues j
  let c := groupCenter S T g
  let p := groupParameters S T g
  have hwidth : |μ - c| < p.h + 1 / 2 := by
    have htri := abs_sub_le μ u c
    have hown := own_group_distance S T g u hu
    change |u - c| ≤ p.h at hown
    linarith
  by_contra hband
  have hlarge : p.a ≤ |μ - c| := le_of_not_gt hband
  have ha : p.h < |μ - c| := by
    have hb := p.b_pos
    dsimp [GroupParameters.a] at hlarge
    linarith
  have hsig (s : ℝ) (hs : s ∈ S) : p.H ≤ |s - c| := sigma_group_distance S T hsep g s hs
  have hcomp (u : ℝ) (hu : u ∈ T) : |u - c| ≤ p.h ∨ p.h + 2 ≤ |u - c| := by
    simpa only [abs_sub_comm] using group_complement_distance S T hsep g u hu
  have hne : ∀ k, hA.eigenvalues k ≠ μ := by
    intro k heq
    rcases hspec k with hk | hk
    · have h := hsig _ hk
      rw [heq] at h
      have hH : p.H = p.h + 1 := rfl
      linarith
    · rcases hcomp _ hk with h | h <;> rw [heq] at h <;> linarith
  have hproduct (s u : ℝ) (hs : s ∈ S) (hu : u ∈ T)
      (hside : (μ < s ∧ μ < u) ∨ (s < μ ∧ u < μ)) :
      3 / 4 ≤ (s - μ) * (u - μ) := by
    have h := strip_same_side_product p (μ - c) (s - c) (u - c) hlarge hwidth
      (hsig s hs) (hcomp u hu) (by
        rcases hside with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩)
    convert h using 1 <;> ring
  have hp : ∀ s ∈ S, ∀ u ∈ T, μ < s → μ < u → ‖V‖ ^ 2 < (s - μ) * (u - μ) := by
    intro s hs u hu h₀ h₁
    exact hnorm.trans_le (hproduct s u hs hu (Or.inl ⟨h₀, h₁⟩))
  have hm : ∀ s ∈ S, ∀ u ∈ T, s < μ → u < μ → ‖V‖ ^ 2 < (μ - s) * (μ - u) := by
    intro s hs u hu h₀ h₁
    have h := hnorm.trans_le (hproduct s u hs hu (Or.inr ⟨h₀, h₁⟩))
    convert h using 1 <;> ring
  have hz := directional_product_eigenvector_zero A V hA hV S T μ hspec hne h₀ h₁ hp hm
    ((hA.add hV).eigenvectorBasis j) (toEuclideanLin_eigenvectorBasis (hA.add hV) j)
  have hn := (hA.add hV).eigenvectorBasis.orthonormal.1 j
  rw [hz] at hn
  simp at hn

/-- Section 2 supplies the exact group cover consumed by both finite defect arguments. -/
theorem offDiagonal_group_cover (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ u ∈ T, 1 ≤ |s - u|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 < 3 / 4) (j : Fin n)
    (hj : (hA.add hV).eigenvalues j ∉ openNeighborhood (S : Set ℝ) (1 / 2)) :
    ∃ g : SpectralGroup S T, (hA.add hV).eigenvalues j ∈ groupBand S T g := by
  let δ := localizationDelta (‖V‖ ^ 2)
  have hδ0 : 0 ≤ δ := localizationDelta_nonneg _ (sq_nonneg _)
  have hδ : δ < 1 / 2 := localizationDelta_lt_half _ (sq_nonneg _) hnorm
  have hquad : δ * (1 + δ) = ‖V‖ ^ 2 := localizationDelta_equation _ (sq_nonneg _)
  rcases offDiagonal_spectral_localization A V hA hV S T hspec hsep h₀ h₁ δ hδ0 hquad j with
    ⟨s, hs, hclose⟩ | ⟨u, hu, hclose⟩
  · exact False.elim (hj ⟨s, hs, hclose.trans_lt hδ⟩)
  · let g := groupOf S T u hu
    exact ⟨g, localized_eigenvalue_in_groupBand A V hA hV S T hspec hsep h₀ h₁ hnorm
      δ hδ g j u (groupOf_mem S T u hu) hclose⟩

/-- The finite catalog conclusion at normalized gap one, with no localization assumptions. -/
theorem off_diagonal_threshold_normalized (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ u ∈ T, 1 ≤ |s - u|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 < 3 / 4) :
    ‖spectralProjection A hA (S : Set ℝ) - spectralProjection (A + V) (hA.add hV)
      (openNeighborhood (S : Set ℝ) (1 / 2))‖ < 1 := by
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have h := hsep s hs s ht
    norm_num at h
  have hpart := spectralProjection_partition A hA S T hspec hdisj
  have hsep' : ∀ t ∈ T, ∀ s ∈ S, 1 ≤ |t - s| := by
    intro t ht s hs
    rw [abs_sub_comm]
    exact hsep s hs t ht
  exact catalog_normalized_of_group_covers A V hA hV S T hspec hsep h₀ h₁ hnorm.le
    (offDiagonal_group_cover A V hA hV S T hspec hsep h₀ h₁ hnorm)
    (offDiagonal_group_cover A V hA hV T S (fun j => (hspec j).symm) hsep'
      (by simpa [hpart] using h₁) (by simpa [hpart] using h₀) hnorm)

end Proof
