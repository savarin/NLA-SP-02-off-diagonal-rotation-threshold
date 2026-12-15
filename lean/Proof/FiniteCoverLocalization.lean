module

public import Proof.SpectralLocalization
import Mathlib.Tactic

set_option linter.style.header false

/-! Localization with a prescribed common radius at an arbitrary positive spectral gap. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

/-- Positive same-side distances separated by d have product above δ(d+δ). -/
theorem separated_same_side_product_gap (a b d δ : ℝ) (hd : 0 < d) (hδ : 0 ≤ δ)
    (ha : δ < a) (hb : δ < b) (hsep : d ≤ |a - b|) : δ * (d + δ) < a * b := by
  have hh (a b : ℝ) (ha : δ < a) (hb : δ < b) (hgap : d ≤ b - a) :
      δ * (d + δ) < a * b := by
    have ha0 : 0 ≤ a := hδ.trans ha.le
    have hprod := mul_le_mul_of_nonneg_left (show a + d ≤ b by linarith) ha0
    have hpos : 0 < (a - δ) * (a + δ + d) := mul_pos (sub_pos.mpr ha) (by linarith)
    nlinarith
  rcases le_total a b with hab | hba
  · apply hh a b ha hb
    rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hsep
    linarith
  · have he := hh b a hb ha (by
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hsep
      linarith)
    nlinarith

/-- A norm bound by δ(d+δ), rather than equality, permits one radius for all compressions. -/
theorem offDiagonal_spectral_localization_gap {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (d : ℝ) (hd : 0 < d) (hsep : ∀ s ∈ S, ∀ u ∈ T, d ≤ |s - u|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (hquad : ‖V‖ ^ 2 ≤ δ * (d + δ)) (j : Fin n) :
    (∃ s ∈ S, |(hA.add hV).eigenvalues j - s| ≤ δ) ∨
      ∃ u ∈ T, |(hA.add hV).eigenvalues j - u| ≤ δ := by
  by_contra h
  push Not at h
  obtain ⟨hS, hT⟩ := h
  let t := (hA.add hV).eigenvalues j
  have hS' : ∀ s ∈ S, δ < |t - s| := by intro s hs; exact hS s hs
  have hT' : ∀ u ∈ T, δ < |t - u| := by intro u hu; exact hT u hu
  have hne : ∀ k, hA.eigenvalues k ≠ t := by
    intro k heq
    rcases hspec k with hk | hk
    · have h := hS' _ hk
      rw [heq, sub_self, abs_zero] at h
      linarith
    · have h := hT' _ hk
      rw [heq, sub_self, abs_zero] at h
      linarith
  have hp : ∀ s ∈ S, ∀ u ∈ T, t < s → t < u → ‖V‖ ^ 2 < (s - t) * (u - t) := by
    intro s hs u hu hts htu
    apply lt_of_le_of_lt hquad
    apply separated_same_side_product_gap _ _ d δ hd hδ
    · simpa [abs_of_neg (sub_neg.mpr hts)] using hS' s hs
    · simpa [abs_of_neg (sub_neg.mpr htu)] using hT' u hu
    · simpa only [show (s - t) - (u - t) = s - u by ring] using hsep s hs u hu
  have hm : ∀ s ∈ S, ∀ u ∈ T, s < t → u < t → ‖V‖ ^ 2 < (t - s) * (t - u) := by
    intro s hs u hu hst hut
    apply lt_of_le_of_lt hquad
    apply separated_same_side_product_gap _ _ d δ hd hδ
    · simpa [abs_of_pos (sub_pos.mpr hst)] using hS' s hs
    · simpa [abs_of_pos (sub_pos.mpr hut)] using hT' u hu
    · simpa only [show (t - s) - (t - u) = -(s - u) by ring, abs_neg] using hsep s hs u hu
  have hz := directional_product_eigenvector_zero A V hA hV S T t hspec hne h₀ h₁ hp hm
    ((hA.add hV).eigenvectorBasis j) (toEuclideanLin_eigenvectorBasis (hA.add hV) j)
  have hn := (hA.add hV).eigenvectorBasis.orthonormal.1 j
  rw [hz] at hn
  simp at hn

noncomputable def physicalLocalizationRadius (d v : ℝ) : ℝ :=
  (Real.sqrt (d ^ 2 + 4 * v ^ 2) - d) / 2

theorem physicalLocalizationRadius_nonneg (d v : ℝ) (hd : 0 < d) :
    0 ≤ physicalLocalizationRadius d v := by
  have hs := Real.sq_sqrt (show 0 ≤ d ^ 2 + 4 * v ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (d ^ 2 + 4 * v ^ 2)
  dsimp [physicalLocalizationRadius]
  nlinarith [sq_nonneg v]

theorem physicalLocalizationRadius_equation (d v : ℝ) :
    physicalLocalizationRadius d v * (d + physicalLocalizationRadius d v) = v ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ d ^ 2 + 4 * v ^ 2 by positivity)
  dsimp [physicalLocalizationRadius]
  nlinarith

theorem physicalLocalizationRadius_lt_half (d v : ℝ) (hd : 0 < d) (hv : 0 ≤ v)
    (hsmall : v < (Real.sqrt 3 / 2) * d) : physicalLocalizationRadius d v < d / 2 := by
  have hsq : v ^ 2 < 3 / 4 * d ^ 2 := by
    have hh := (sq_lt_sq₀ hv (mul_nonneg (by positivity) hd.le)).2 hsmall
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hh
    norm_num at hh ⊢
    exact hh
  have hs := Real.sq_sqrt (show 0 ≤ d ^ 2 + 4 * v ^ 2 by positivity)
  have hn := Real.sqrt_nonneg (d ^ 2 + 4 * v ^ 2)
  dsimp [physicalLocalizationRadius]
  nlinarith

end Proof
