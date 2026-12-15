module

public import Proof.UniformMargin
public import Proof.ProjectionSingular
public import Proof.GroupLocalization
import Mathlib.Tactic

set_option linter.style.header false

/-! Connecting the quantitative Section 4–6 inputs at a normalized norm-attaining vector. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

theorem spectralProjection_univ_apply (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (z : EuclideanSpace ℂ (Fin n)) : toEuclideanLin (spectralProjection B hB Set.univ) z = z := by
  apply ext_basis hB.eigenvectorBasis
  intro j
  simp [inner_spectralProjection]

theorem spectralProjection_set_congr (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (S T : Set ℝ) (h : ∀ j, hB.eigenvalues j ∈ S ↔ hB.eigenvalues j ∈ T) :
    spectralProjection B hB S = spectralProjection B hB T := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  apply ext_basis hB.eigenvectorBasis
  intro j
  simp only [inner_spectralProjection, h j]

/-- Localization identifies the open half-neighborhood projection with any intermediate radius. -/
theorem localized_sigma_projection (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (S T : Finset ℝ) (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (δ r : ℝ) (hδ : δ < r) (hr : r < 1 / 2)
    (hloc : ∀ j, (∃ s ∈ S, |hB.eigenvalues j - s| ≤ δ) ∨
      ∃ t ∈ T, |hB.eigenvalues j - t| ≤ δ) :
    spectralProjection B hB (openNeighborhood (S : Set ℝ) (1 / 2)) =
      spectralProjection B hB (openNeighborhood (S : Set ℝ) r) := by
  apply spectralProjection_set_congr
  intro j
  constructor
  · rintro ⟨s, hs, hjs⟩
    rcases hloc j with ⟨u, hu, hju⟩ | ⟨u, hu, hju⟩
    · exact ⟨u, hu, hju.trans_lt hδ⟩
    · have htri := abs_sub_le s (hB.eigenvalues j) u
      rw [abs_sub_comm s (hB.eigenvalues j)] at htri
      have hh := hsep s hs u hu
      linarith
  · rintro ⟨s, hs, hjs⟩
    exact ⟨s, hs, hjs.trans hr⟩

set_option maxHeartbeats 1200000 in
-- Finite spectral sums and the matrix/continuous-linear-map coercions need extra elaboration steps.
/-- Equation (absolute) for the actual normalized matrix norm-attainer. -/
theorem normalized_attainer_margin (C : ℝ) (hC : 1 ≤ C)
    (hsepC : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
      (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
      ‖spectralProjection A hA I * spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l)
    (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    (S T : Finset ℝ) (hS : S.Nonempty)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 < 3 / 4) (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    (hFz : toEuclideanLin (spectralProjection (A + V) (hA.add hV)
      (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ) z = z)
    (hmax : ‖toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z‖ =
      ‖spectralProjection A hA (S : Set ℝ) * spectralProjection (A + V) (hA.add hV)
        (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ‖) :
    uniformMargin C ≤ ‖z - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z‖ := by
  let B := A + V
  let hB := hA.add hV
  let P := spectralProjection A hA (S : Set ℝ)
  let Q := spectralProjection B hB (openNeighborhood (S : Set ℝ) (1 / 2))
  let F := spectralProjection B hB (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ
  let p := toEuclideanLin P
  let f := toEuclideanLin F
  let q := ‖p z‖
  let y := z - p z
  let ρ := ‖y‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  by_cases hlarge : 1 / 2 ≤ ρ
  · exact (uniformMargin_le_half C hC).trans hlarge
  have hsmall : ρ < 1 / 2 := lt_of_not_ge hlarge
  have hpy := spectralProjection_pythagoras A hA (S : Set ℝ) z
  change ‖z‖ ^ 2 = q ^ 2 + ρ ^ 2 at hpy
  rw [hz] at hpy
  have hq : 3 / 4 ≤ q ^ 2 := by nlinarith
  have hq1 : q ≤ 1 := by
    have hh := spectralProjection_apply_norm_le A hA (S : Set ℝ) z
    simpa only [hz] using hh
  have hsing := spectral_projection_singular_equations A B hA hB (S : Set ℝ)
    (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ z hz hFz hmax
  change f (p z) = ((q ^ 2 : ℝ) : ℂ) • z ∧
    (y - f y) - p (y - f y) = ((q ^ 2 : ℝ) : ℂ) • y ∧ ‖y - f y‖ = q * ρ at hsing
  have hFapply (w) : f w = w - toEuclideanLin Q w := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) F w = _
    dsimp only [F]
    rw [spectralProjection_compl, map_sub, map_one]
    rfl
  have hQz : toEuclideanLin Q z = 0 := by
    have hh : f z = z := hFz
    rw [hFapply] at hh
    exact sub_eq_self.mp hh
  let δ := localizationDelta (‖V‖ ^ 2)
  let r := (δ + 1 / 2) / 2
  have hδ0 : 0 ≤ δ := localizationDelta_nonneg _ (sq_nonneg _)
  have hδ : δ < 1 / 2 := localizationDelta_lt_half _ (sq_nonneg _) hnorm
  have hr : r < 1 / 2 := by dsimp [r]; linarith
  have hδr : δ < r := by dsimp [r]; linarith
  have hQeq : Q = spectralProjection B hB (openNeighborhood (S : Set ℝ) r) :=
    localized_sigma_projection B hB S T hsep δ r hδr hr
      (offDiagonal_spectral_localization A V hA hV S T hspec hsep h₀ h₁ δ hδ0
        (localizationDelta_equation _ (sq_nonneg _)))
  have hV1 : ‖B - A‖ ≤ 1 := by dsimp [B]; rw [add_sub_cancel_left]; nlinarith [norm_nonneg V]
  let x := fun g : SpectralGroup S T => toEuclideanLin (spectralProjection B hB (groupBand S T g)) z
  have hsupp (g) : toEuclideanLin (spectralProjection B hB (groupBand S T g)) (x g) = x g :=
    spectralProjection_idem B hB _ z
  have hdisj : ∀ g k : SpectralGroup S T, g ≠ k → Disjoint (groupBand S T g) (groupBand S T k) := by
    intro g k hne
    rw [Set.disjoint_left]
    intro t hg hk
    exact hne (groupBand_unique S T hsep g k t hg hk)
  have hxsum : (∑ g, x g) = z := group_projection_sum B hB S T hsep
    (offDiagonal_group_cover A V hA hV S T hspec hsep h₀ h₁ hnorm) z hQz
  have hunit : (∑ g, ‖x g‖ ^ 2) = 1 := by
    have hh := orthogonal_family_norm_sq x (fun g k hne => by
      simpa only [spectralProjection_univ_apply] using
        spectral_family_orthogonal B hB (groupBand S T) hdisj x hsupp Set.univ g k hne)
    rw [hxsum, hz] at hh
    nlinarith
  have hxtail (t : ℝ) (ht : 1 ≤ t) :
      familyNorm (fun g => toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t))
        (x g)) ≤ 6 * C / t := by
    apply uniform_group_tail C hC hsepC A B hA hB (S : Set ℝ) t ht hV1
      (groupBand S T) hdisj x hsupp hunit
    rw [hxsum]
    exact uniform_new_tail C hC hsepC A B hA hB (S : Set ℝ)
      (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ q t hq ht hV1 z hz hsing.1
  have hytail (t : ℝ) (ht : 1 ≤ t) :
      ‖toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t)) y‖ ≤ 4 * C * ρ / t := by
    apply uniform_y_tail C hC hsepC A B hA hB (S : Set ℝ) r q ρ t hr hq hq1 hρ ht hV1 y
    · rw [← hQeq]
      change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (spectralProjection A hA (S : Set ℝ)ᶜ)
        (toEuclideanLin Q y) = _
      rw [spectralProjection_compl, map_sub, map_one]
      have hh := hsing.2.1
      rw [hFapply] at hh
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      change toEuclideanLin Q y - p (toEuclideanLin Q y) = ((q ^ 2 : ℝ) : ℂ) • y
      simpa only [sub_sub_cancel] using! hh
    · rw [← hQeq]
      have hh := hsing.2.2
      rw [hFapply] at hh
      simpa only [sub_sub_cancel] using! hh
  let own := canonicalOwn A hA S T hspec
  let τ := canonicalMass A hA S T hspec
  let d := fun j : ComplementIndex A hA S => oldDistance S (hA.eigenvalues j)
  let ξ := fun j : ComplementIndex A hA S => inner ℂ (hA.eigenvectorBasis j) (x (own j))
  let yrow := fun j : ComplementIndex A hA S => inner ℂ (hA.eigenvectorBasis j) y
  have hτboth (j : ComplementIndex A hA S) : 1 / 2 ≤ τ j ∧ τ j ≤ d j :=
    canonical_windowMass_bounds S T hS hsep (own j) _
      (groupOf_mem S T _ ((hspec j).resolve_left j.property))
  have hd (j : ComplementIndex A hA S) : 1 ≤ d j := oldDistance_ge_one S T hS hsep _
    ((hspec j).resolve_left j.property)
  have hpy0 : p y = 0 := by
    change toEuclideanLin P (z - toEuclideanLin P z) = 0
    rw [map_sub]
    have hh : toEuclideanLin P (toEuclideanLin P z) = toEuclideanLin P z :=
      spectralProjection_idem A hA (S : Set ℝ) z
    rw [hh, sub_self]
  have hycoeff (j : ComplementIndex A hA S) : yrow j = inner ℂ (hA.eigenvectorBasis j) z := by
    dsimp [yrow, y, p, P]
    have hj : hA.eigenvalues j ∉ (S : Set ℝ) := j.property
    simp [inner_sub_right, inner_spectralProjection, hj]
  have hmom := spectral_moments_from_tails A hA S hS own x y τ hd (fun j => (hτboth j).2)
    C ρ hC hρ hunit.le (by rw [show toEuclideanLin P y = 0 from hpy0, sub_zero])
    hytail hxtail
  have hdist := canonical_distribution_estimates A V hA hV S T hS hspec hsep h₀ h₁
    hnorm.le x hsupp hunit
  dsimp only [canonicalRow] at hdist
  have hsumcoeff (j : ComplementIndex A hA S) :
      (∑ g, inner ℂ (hA.eigenvectorBasis j) (x g)) = yrow j := by
    rw [← inner_sum, hxsum, hycoeff]
  simp_rw [hsumcoeff] at hdist
  apply paper_uniform_margin d τ ξ yrow (fun j => by linarith [(hτboth j).1])
    (fun j => (hτboth j).2) C ρ hC hρ
  · rw [old_complement_coeff_norm]
    rw [show toEuclideanLin P y = 0 from hpy0, sub_zero]
  · exact hdist.1
  · exact hmom.2.1
  · exact hmom.1
  · exact hmom.2.2 _ (uniformCutoff_ge_one C hC)
  · exact hdist.2 _ (uniformCutoff_ge_one C hC)

end Proof
