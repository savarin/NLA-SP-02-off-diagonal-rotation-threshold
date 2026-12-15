module

public import Proof.UniformAssembly
import Mathlib.Tactic

set_option linter.style.header false

/-! The two directed gaps and normalized uniform projection bound. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

noncomputable def uniformTheta (C : ℝ) : ℝ := Real.sqrt (1 - uniformMargin C ^ 2)

theorem uniformTheta_bounds (C : ℝ) (hC : 1 ≤ C) : 0 ≤ uniformTheta C ∧ uniformTheta C < 1 := by
  have hγ := uniformMargin_pos C hC
  have hγh := uniformMargin_le_half C hC
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  apply (Real.sqrt_lt (by nlinarith : (0 : ℝ) ≤ 1 - uniformMargin C ^ 2)
    (by norm_num : (0 : ℝ) ≤ 1)).mpr
  nlinarith

set_option maxHeartbeats 600000 in
-- Finite spectral sums and the matrix/continuous-linear-map coercions need extra elaboration steps.
theorem normalized_directed_uniform_bound (C : ℝ) (hC : 1 ≤ C)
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
    (hnorm : ‖V‖ ^ 2 < 3 / 4) :
    ‖spectralProjection A hA (S : Set ℝ) * spectralProjection (A + V) (hA.add hV)
      (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ‖ ≤ uniformTheta C := by
  let M := spectralProjection A hA (S : Set ℝ) * spectralProjection (A + V) (hA.add hV)
    (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ
  by_cases hzero : ‖M‖ = 0
  · change ‖M‖ ≤ _
    rw [hzero]
    exact (uniformTheta_bounds C hC).1
  have hpos : 0 < ‖M‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  obtain ⟨z, hz, hFz, hmax⟩ := exists_projection_norm_attainer A (A + V) hA (hA.add hV)
    (S : Set ℝ) (openNeighborhood (S : Set ℝ) (1 / 2))ᶜ hpos
  have hγ := normalized_attainer_margin C hC hsepC A V hA hV S T hS hspec hsep h₀ h₁ hnorm
    z hz hFz hmax
  have hp := spectralProjection_pythagoras A hA (S : Set ℝ) z
  rw [hz, hmax] at hp
  have hγ0 := uniformMargin_pos C hC
  have hγh := uniformMargin_le_half C hC
  apply (Real.le_sqrt (norm_nonneg _) (by nlinarith : 0 ≤ 1 - uniformMargin C ^ 2)).mpr
  change ‖M‖ ^ 2 ≤ _
  nlinarith [norm_nonneg (z - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z)]

set_option maxHeartbeats 1000000 in
-- Finite spectral sums and the matrix/continuous-linear-map coercions need extra elaboration steps.
/-- Two directed product bounds give the same bound for the difference of spectral projections. -/
theorem spectralProjection_gap_le_of_directed (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ) (θ : ℝ) (hθ : 0 ≤ θ)
    (h₀ : ‖spectralProjection A hA S * (1 - spectralProjection B hB T)‖ ≤ θ)
    (h₁ : ‖(1 - spectralProjection A hA S) * spectralProjection B hB T‖ ≤ θ) :
    ‖spectralProjection A hA S - spectralProjection B hB T‖ ≤ θ := by
  let P := spectralProjection A hA S
  let Q := spectralProjection B hB T
  let p := toEuclideanLin P
  let q := toEuclideanLin Q
  have hP : star P = P := (isHermitian_iff_isSelfAdjoint.mp (spectralProjection_isHermitian A hA S)).star_eq
  have hQ : star Q = Q := (isHermitian_iff_isSelfAdjoint.mp (spectralProjection_isHermitian B hB T)).star_eq
  have hn₀ : ‖(1 - Q) * P‖ ≤ θ := by
    have he : (1 - Q) * P = star (P * (1 - Q)) := by simp [star_mul, star_sub, hP, hQ]
    rw [he, norm_star]
    exact h₀
  have hn₁ : ‖Q * (1 - P)‖ ≤ θ := by
    have he : Q * (1 - P) = star ((1 - P) * Q) := by simp [star_mul, star_sub, hP, hQ]
    rw [he, norm_star]
    exact h₁
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hθ
  intro z
  have hpId (w) : p (p w) = p w := spectralProjection_idem A hA S w
  have he₀ (w : EuclideanSpace ℂ (Fin n)) :
      toEuclideanLin ((1 - Q) * P) w = p w - q (p w) := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((1 - Q) * P) w = _
    rw [map_mul, map_sub, map_one]
    rfl
  have he₁ (w : EuclideanSpace ℂ (Fin n)) :
      toEuclideanLin (Q * (1 - P)) w = q (w - p w) := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Q * (1 - P)) w = _
    rw [map_mul, map_sub, map_one]
    rfl
  have ha : ‖p z - q (p z)‖ ≤ θ * ‖p z‖ := by
    have hh := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) ((1 - Q) * P)).le_opNorm (p z)
    change ‖toEuclideanLin ((1 - Q) * P) (p z)‖ ≤ _ at hh
    rw [he₀, hpId, l2_opNorm_toEuclideanCLM] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hn₀ (norm_nonneg _))
  have hb : ‖q (z - p z)‖ ≤ θ * ‖z - p z‖ := by
    have hh := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Q * (1 - P))).le_opNorm (z - p z)
    change ‖toEuclideanLin (Q * (1 - P)) (z - p z)‖ ≤ _ at hh
    have hz0 : p (z - p z) = 0 := by rw [map_sub, hpId, sub_self]
    rw [he₁, hz0, sub_zero, l2_opNorm_toEuclideanCLM] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hn₁ (norm_nonneg _))
  have hsq₀ := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have hsq₁ := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hp := spectralProjection_pythagoras A hA S z
  have hq₀ := spectralProjection_pythagoras B hB T (p z)
  have hq₁ := spectralProjection_pythagoras B hB T (z - p z)
  have hgap := spectralProjection_gap_sq A B hA hB S T z
  change ‖z‖ ^ 2 = ‖p z‖ ^ 2 + ‖z - p z‖ ^ 2 at hp
  change ‖p z‖ ^ 2 = ‖q (p z)‖ ^ 2 + ‖p z - q (p z)‖ ^ 2 at hq₀
  change ‖z - p z‖ ^ 2 = ‖q (z - p z)‖ ^ 2 + ‖(z - p z) - q (z - p z)‖ ^ 2 at hq₁
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hθ (norm_nonneg _))).mp
  change ‖toEuclideanLin (P - Q) z‖ ^ 2 ≤ (θ * ‖z‖) ^ 2
  change ‖toEuclideanLin (P - Q) z‖ ^ 2 + ‖q (p z)‖ ^ 2 +
    ‖(z - p z) - q (z - p z)‖ ^ 2 = ‖z‖ ^ 2 at hgap
  have hpθ := congrArg (fun r : ℝ => θ ^ 2 * r) hp
  simp only [mul_add] at hpθ
  nlinarith

end Proof
