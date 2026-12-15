module

public import Proof.GroupDefect
public import Proof.GroupBands
public import Proof.ProjectionGap
import Mathlib.Tactic

set_option linter.style.header false

/-! The two directed defect arguments, with Section 2's band cover isolated explicitly. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A disjoint band cover decomposes every vector killed by the complementary projection. -/
theorem group_projection_sum (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (S T : Finset ℝ) (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (hcover : ∀ j, hB.eigenvalues j ∉ openNeighborhood (S : Set ℝ) (1 / 2) →
      ∃ g : SpectralGroup S T, hB.eigenvalues j ∈ groupBand S T g)
    (z : EuclideanSpace ℂ (Fin n))
    (hz : toEuclideanLin (spectralProjection B hB (openNeighborhood (S : Set ℝ) (1 / 2))) z = 0) :
    (∑ g : SpectralGroup S T, toEuclideanLin (spectralProjection B hB (groupBand S T g)) z) = z := by
  classical
  apply ext_basis hB.eigenvectorBasis
  intro j
  rw [inner_sum]
  simp_rw [inner_spectralProjection]
  by_cases hj : hB.eigenvalues j ∈ openNeighborhood (S : Set ℝ) (1 / 2)
  · have hcoeff := congrArg (inner ℂ (hB.eigenvectorBasis j)) hz
    rw [inner_spectralProjection] at hcoeff
    simp only [hj, ite_true, one_mul, inner_zero_right] at hcoeff
    simp [hcoeff]
  · obtain ⟨g, hg⟩ := hcover j hj
    rw [Finset.sum_eq_single g]
    · simp [hg]
    · intro k _ hkg
      have hk : hB.eigenvalues j ∉ groupBand S T k := by
        intro hk
        exact hkg (groupBand_unique S T hsep k g _ hk hg)
      simp [hk]
    · simp

/-- One directed defect is zero, provided Section 2's band cover holds. -/
theorem canonical_defect_zero_of_cover (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4)
    (hcover : ∀ j, (hA.add hV).eigenvalues j ∉ openNeighborhood (S : Set ℝ) (1 / 2) →
      ∃ g : SpectralGroup S T, (hA.add hV).eigenvalues j ∈ groupBand S T g)
    (z : EuclideanSpace ℂ (Fin n))
    (hpz : toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z = z)
    (hqz : toEuclideanLin (spectralProjection (A + V) (hA.add hV)
      (openNeighborhood (S : Set ℝ) (1 / 2))) z = 0) : z = 0 := by
  classical
  let x (g : SpectralGroup S T) :=
    toEuclideanLin (spectralProjection (A + V) (hA.add hV) (groupBand S T g)) z
  have hsum : (∑ g, x g) = z := group_projection_sum (A + V) (hA.add hV) S T hsep hcover z hqz
  have hgeoσ (g : SpectralGroup S T) (s : ℝ) (hs : s ∈ (S : Set ℝ)) :
      (groupParameters S T g).H ≤ |groupCenter S T g - s| := by
    rw [abs_sub_comm]
    exact sigma_group_distance S T hsep g s hs
  have hgeoc (g : SpectralGroup S T) (j : OldIndex A hA (S : Set ℝ)ᶜ) :
      |groupCenter S T g - hA.eigenvalues j| ≤ (groupParameters S T g).h ∨
        (groupParameters S T g).h + 2 ≤ |groupCenter S T g - hA.eigenvalues j| := by
    exact group_complement_distance S T hsep g _ ((hspec j).resolve_left j.property)
  have hdisj (g k : SpectralGroup S T) (hne : g ≠ k) :
      groupCenter S T g + (groupParameters S T g).H ≤
        groupCenter S T k - (groupParameters S T k).H ∨
      groupCenter S T k + (groupParameters S T k).H ≤
        groupCenter S T g - (groupParameters S T g).H := by
    simp only [groupLeft_centered, groupRight_centered]
    exact group_windows_disjoint S T hsep g k hne
  have hown (j : OldIndex A hA (S : Set ℝ)ᶜ) : ∃ g : SpectralGroup S T,
      groupCenter S T g - (groupParameters S T g).H < hA.eigenvalues j ∧
        hA.eigenvalues j < groupCenter S T g + (groupParameters S T g).H := by
    have hj : hA.eigenvalues j ∈ T := (hspec j).resolve_left j.property
    refine ⟨groupOf S T _ hj, ?_⟩
    simp only [groupLeft_centered, groupRight_centered]
    exact group_point_inside_window S T ⟨_, hj⟩
  have hz := localized_group_defect_zero A V hA hV (S : Set ℝ) h₀ h₁ hnorm
    (groupParameters S T) (groupCenter S T) hgeoσ hgeoc hdisj hown x
    (fun g => spectralProjection_idem (A + V) (hA.add hV) (groupBand S T g) z)
    (by rw [hsum]; exact hpz)
  exact hsum ▸ hz.2

/-- On the old spectrum, the two finite sets give complementary projections. -/
theorem spectralProjection_partition (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S T : Finset ℝ) (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hdisj : Disjoint S T) :
    spectralProjection A hA (T : Set ℝ) = 1 - spectralProjection A hA (S : Set ℝ) := by
  apply toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro z
  apply ext_basis hA.eigenvectorBasis
  intro j
  rw [map_sub, map_one, sub_apply, one_apply_eq_self]
  change inner ℂ (hA.eigenvectorBasis j)
    (toEuclideanLin (spectralProjection A hA (T : Set ℝ)) z) =
      inner ℂ (hA.eigenvectorBasis j) (z - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z)
  rw [inner_sub_right, inner_spectralProjection, inner_spectralProjection]
  rcases hspec j with hj | hj
  · have ht : hA.eigenvalues j ∉ T := fun ht => Finset.disjoint_left.mp hdisj hj ht
    simp [hj, ht]
  · have hs : hA.eigenvalues j ∉ S := fun hs => Finset.disjoint_left.mp hdisj hs hj
    simp [hj, hs]

/-- The half-neighborhoods of the two old sets are disjoint, even at distance exactly one. -/
theorem half_neighborhoods_disjoint (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) :
    Disjoint (openNeighborhood (S : Set ℝ) (1 / 2)) (openNeighborhood (T : Set ℝ) (1 / 2)) := by
  rw [Set.disjoint_left]
  intro x ⟨s, hs, hxs⟩ ⟨t, ht, hxt⟩
  have h := abs_sub_le s x t
  rw [abs_sub_comm s x] at h
  linarith [hsep s hs t ht]

/-- Both directed defects, hence the strict finite gap, follow from the two localization covers. -/
theorem catalog_normalized_of_group_covers (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4)
    (hcover : ∀ j, (hA.add hV).eigenvalues j ∉ openNeighborhood (S : Set ℝ) (1 / 2) →
      ∃ g : SpectralGroup S T, (hA.add hV).eigenvalues j ∈ groupBand S T g)
    (hcover' : ∀ j, (hA.add hV).eigenvalues j ∉ openNeighborhood (T : Set ℝ) (1 / 2) →
      ∃ g : SpectralGroup T S, (hA.add hV).eigenvalues j ∈ groupBand T S g) :
    ‖spectralProjection A hA (S : Set ℝ) - spectralProjection (A + V) (hA.add hV)
      (openNeighborhood (S : Set ℝ) (1 / 2))‖ < 1 := by
  classical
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
  apply spectralProjection_gap_lt_one_of_no_defect
  · exact canonical_defect_zero_of_cover A V hA hV S T hspec hsep h₀ h₁ hnorm hcover
  · intro z hpz hqz
    apply canonical_defect_zero_of_cover A V hA hV T S (fun j => (hspec j).symm)
      hsep' (by simpa [hpart] using h₁) (by simpa [hpart] using h₀) hnorm hcover' z
    · change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (spectralProjection A hA (T : Set ℝ)) z = z
      rw [hpart, map_sub, map_one]
      change z - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z = z
      rw [hpz, sub_zero]
    · apply ext_basis (hA.add hV).eigenvectorBasis
      intro j
      rw [inner_spectralProjection, inner_zero_right]
      by_cases hj : (hA.add hV).eigenvalues j ∈ openNeighborhood (S : Set ℝ) (1 / 2)
      · have ht : (hA.add hV).eigenvalues j ∉ openNeighborhood (T : Set ℝ) (1 / 2) :=
          fun ht => Set.disjoint_left.mp (half_neighborhoods_disjoint S T hsep) hj ht
        simp only [ht, ite_false, zero_mul]
      · have hc := congrArg (inner ℂ ((hA.add hV).eigenvectorBasis j)) hqz
        rw [inner_spectralProjection] at hc
        simp only [hj, ite_false, zero_mul] at hc
        simp [← hc]

end Proof
