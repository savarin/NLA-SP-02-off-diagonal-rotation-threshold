module

public import Proof.ProductCertificate
import Mathlib.Tactic

set_option linter.style.header false

/-! Section 2: directional exclusion and the closed δ-neighborhood spectral inclusion. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Turn finite old same-side product bounds into the directional Schur certificate. -/
theorem directional_product_eigenvector_zero (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ) (t : ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hne : ∀ j, hA.eigenvalues j ≠ t)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hp : ∀ s ∈ S, ∀ u ∈ T, t < s → t < u → ‖V‖ ^ 2 < (s - t) * (u - t))
    (hm : ∀ s ∈ S, ∀ u ∈ T, s < t → u < t → ‖V‖ ^ 2 < (t - s) * (t - u))
    (z : EuclideanSpace ℂ (Fin n)) (heig : toEuclideanLin (A + V) z = (t : ℂ) • z) : z = 0 := by
  let Xp := (S.filter (fun s => t < s)).image (fun s => s - t)
  let Yp := (T.filter (fun s => t < s)).image (fun s => s - t)
  let Xm := (S.filter (fun s => s < t)).image (fun s => t - s)
  let Ym := (T.filter (fun s => s < t)).image (fun s => t - s)
  have hXp : ∀ x ∈ Xp, 0 < x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact sub_pos.mpr (Finset.mem_filter.mp hs).2
  have hYp : ∀ y ∈ Yp, 0 < y := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact sub_pos.mpr (Finset.mem_filter.mp hs).2
  have hXm : ∀ x ∈ Xm, 0 < x := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact sub_pos.mpr (Finset.mem_filter.mp hs).2
  have hYm : ∀ y ∈ Ym, 0 < y := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact sub_pos.mpr (Finset.mem_filter.mp hs).2
  have hpp : ∀ x ∈ Xp, ∀ y ∈ Yp, ‖V‖ ^ 2 < x * y := by
    intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact hp s (Finset.mem_filter.mp hs).1 u (Finset.mem_filter.mp hu).1
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hu).2
  have hmm : ∀ x ∈ Xm, ∀ y ∈ Ym, ‖V‖ ^ 2 < x * y := by
    intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    exact hm s (Finset.mem_filter.mp hs).1 u (Finset.mem_filter.mp hu).1
      (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hu).2
  obtain ⟨ap, bp, hap, hbp, haxp, hbyp, hprodP⟩ :=
    positive_product_certificate Xp Yp (‖V‖ ^ 2) hXp hYp hpp
  obtain ⟨am, bm, ham, hbm, haxm, hbym, hprodM⟩ :=
    positive_product_certificate Xm Ym (‖V‖ ^ 2) hXm hYm hmm
  apply directional_schur_eigenvector_zero A V hA hV (S : Set ℝ) t hne h₀ h₁
    ap am bp bm (‖V‖ ^ 2) hap ham hbp hbm le_rfl hprodP hprodM
  · intro j hj ht
    exact haxp _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hj, ht⟩, rfl⟩)
  · intro j hj ht
    exact haxm _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hj, ht⟩, rfl⟩)
  · intro j hj ht
    exact hbyp _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨(hspec j).resolve_left hj, ht⟩, rfl⟩)
  · intro j hj ht
    exact hbym _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨(hspec j).resolve_left hj, ht⟩, rfl⟩)
  · exact heig

/-- Positive same-side distances separated by one have product greater than δ(1+δ). -/
theorem separated_same_side_product (x y δ : ℝ) (hδ : 0 ≤ δ)
    (hx : δ < x) (hy : δ < y) (hsep : 1 ≤ |x - y|) : δ * (1 + δ) < x * y := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hsep
    have hp := mul_pos (sub_pos.mpr hx) (show 0 < x + 1 + δ by linarith)
    have hq := mul_nonneg (show 0 ≤ y - x - 1 by linarith) (show 0 ≤ x by linarith)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hsep
    have hp := mul_pos (sub_pos.mpr hy) (show 0 < y + 1 + δ by linarith)
    have hq := mul_nonneg (show 0 ≤ x - y - 1 by linarith) (show 0 ≤ y by linarith)
    nlinarith

/-- The finite spectral inclusion, with δ characterized by its quadratic equation. -/
theorem offDiagonal_spectral_localization (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ u ∈ T, 1 ≤ |s - u|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (δ : ℝ) (hδ : 0 ≤ δ) (hquad : δ * (1 + δ) = ‖V‖ ^ 2) (j : Fin n) :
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
    rw [← hquad]
    apply separated_same_side_product _ _ δ hδ
    · simpa [abs_of_neg (sub_neg.mpr hts)] using hS' s hs
    · simpa [abs_of_neg (sub_neg.mpr htu)] using hT' u hu
    · simpa only [show (s - t) - (u - t) = s - u by ring] using hsep s hs u hu
  have hm : ∀ s ∈ S, ∀ u ∈ T, s < t → u < t → ‖V‖ ^ 2 < (t - s) * (t - u) := by
    intro s hs u hu hst hut
    rw [← hquad]
    apply separated_same_side_product _ _ δ hδ
    · simpa [abs_of_pos (sub_pos.mpr hst)] using hS' s hs
    · simpa [abs_of_pos (sub_pos.mpr hut)] using hT' u hu
    · simpa only [show (t - s) - (t - u) = -(s - u) by ring, abs_neg] using hsep s hs u hu
  have hz := directional_product_eigenvector_zero A V hA hV S T t hspec hne h₀ h₁ hp hm
    ((hA.add hV).eigenvectorBasis j) (toEuclideanLin_eigenvectorBasis (hA.add hV) j)
  have hn := (hA.add hV).eigenvectorBasis.orthonormal.1 j
  rw [hz] at hn
  simp at hn

end Proof
