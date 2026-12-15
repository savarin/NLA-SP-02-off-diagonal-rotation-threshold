module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.SpectralProjection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Finite-dimensional projection gaps

The finite-dimensional compactness step in the catalog route: absence of the two defect
spaces implies that the operator-norm gap is strictly below one. No uniform margin is claimed.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- In a finite-dimensional domain, a strict unit-sphere bound is a strict operator-norm bound. -/
theorem matrix_norm_lt_one_of_unit_norm_lt (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 → ‖toEuclideanLin M z‖ < 1) :
    ‖M‖ < 1 := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin n)) with hsub | hnontrivial
  · have hM : toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      exact Subsingleton.elim _ _
    rw [← l2_opNorm_toEuclideanCLM, hM, norm_zero]
    norm_num
  · let T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M
    have hs : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn
      hs T.continuous.norm.continuousOn
    have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hop : ‖T‖ ≤ ‖T z‖ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      intro x hx
      exact hmax (by simpa [Metric.mem_sphere, dist_zero_right] using hx)
    exact hop.trans_lt (h z hz1)

/-- The squared norm identity underlying the two directed gaps. -/
theorem spectralProjection_gap_sq (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    let p := toEuclideanLin (spectralProjection A hA S)
    let q := toEuclideanLin (spectralProjection B hB T)
    ‖toEuclideanLin (spectralProjection A hA S - spectralProjection B hB T) z‖ ^ 2 +
      ‖q (p z)‖ ^ 2 + ‖(z - p z) - q (z - p z)‖ ^ 2 = ‖z‖ ^ 2 := by
  classical
  dsimp only
  let p := toEuclideanLin (spectralProjection A hA S)
  let q := toEuclideanLin (spectralProjection B hB T)
  have hp := spectralProjection_pythagoras A hA S z
  have hq₀ := spectralProjection_pythagoras B hB T (p z)
  have hq₁ := spectralProjection_pythagoras B hB T (z - p z)
  have horth := proj_orthogonal hB.eigenvectorBasis (fun j => indicator_cases _)
    (inner_spectralProjection B hB T) (p z) (z - p z)
  have hdiff : toEuclideanLin (spectralProjection A hA S - spectralProjection B hB T) z =
      (p z - q (p z)) - q (z - p z) := by
    rw [map_sub, LinearMap.sub_apply]
    change p z - q z = _
    rw [map_sub]
    abel
  rw [hdiff, norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero]
  change ‖p z - q (p z)‖ ^ 2 + ‖q (z - p z)‖ ^ 2 + ‖q (p z)‖ ^ 2 +
    ‖(z - p z) - q (z - p z)‖ ^ 2 = ‖z‖ ^ 2
  linarith

/-- Two trivial defect spaces suffice for a strict gap in finite dimension. -/
theorem spectralProjection_gap_lt_one_of_no_defect (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ)
    (h₀ : ∀ z : EuclideanSpace ℂ (Fin n),
      toEuclideanLin (spectralProjection A hA S) z = z →
      toEuclideanLin (spectralProjection B hB T) z = 0 → z = 0)
    (h₁ : ∀ z : EuclideanSpace ℂ (Fin n),
      toEuclideanLin (spectralProjection A hA S) z = 0 →
      toEuclideanLin (spectralProjection B hB T) z = z → z = 0) :
    ‖spectralProjection A hA S - spectralProjection B hB T‖ < 1 := by
  apply matrix_norm_lt_one_of_unit_norm_lt
  intro z hz
  by_contra hlt
  have hge : 1 ≤ ‖toEuclideanLin (spectralProjection A hA S -
      spectralProjection B hB T) z‖ := le_of_not_gt hlt
  let p := toEuclideanLin (spectralProjection A hA S)
  let q := toEuclideanLin (spectralProjection B hB T)
  have heq := spectralProjection_gap_sq A B hA hB S T z
  change ‖toEuclideanLin (spectralProjection A hA S - spectralProjection B hB T) z‖ ^ 2 +
    ‖q (p z)‖ ^ 2 + ‖(z - p z) - q (z - p z)‖ ^ 2 = ‖z‖ ^ 2 at heq
  rw [hz] at heq
  have hnorm₀ : ‖q (p z)‖ = 0 := by
    nlinarith [norm_nonneg (q (p z)), sq_nonneg ‖(z - p z) - q (z - p z)‖]
  have hnorm₁ : ‖(z - p z) - q (z - p z)‖ = 0 := by
    nlinarith [norm_nonneg ((z - p z) - q (z - p z)), sq_nonneg ‖q (p z)‖]
  have hpz : p z = 0 := h₀ (p z) (spectralProjection_idem A hA S z) (norm_eq_zero.mp hnorm₀)
  have hqz : q z = z := by
    have hv := norm_eq_zero.mp hnorm₁
    simpa only [hpz, sub_zero] using (sub_eq_zero.mp hv).symm
  have hz0 : z = 0 := h₁ z hpz hqz
  simp [hz0] at hz

end Proof
