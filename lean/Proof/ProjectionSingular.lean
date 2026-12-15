module

public import Proof.NormAttainer
public import Proof.SingleGroupNorm
public import Proof.SpectralSigned
import Mathlib.Tactic

set_option linter.style.header false

/-! Equation (sing), derived from a norm-attaining vector rather than assumed. -/

@[expose] public section

namespace Proof

open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- A positive directed norm has a unit norm-attainer in the second projection's range. -/
theorem exists_projection_norm_attainer (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ)
    (hpos : 0 < ‖spectralProjection A hA S * spectralProjection B hB T‖) :
    ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧
      toEuclideanLin (spectralProjection B hB T) z = z ∧
      ‖toEuclideanLin (spectralProjection A hA S) z‖ =
        ‖spectralProjection A hA S * spectralProjection B hB T‖ := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin n)) with hsub | hnontrivial
  · have hzero : toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (spectralProjection A hA S * spectralProjection B hB T) = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      exact Subsingleton.elim _ _
    rw [← l2_opNorm_toEuclideanCLM, hzero, norm_zero] at hpos
    exact False.elim (lt_irrefl _ hpos)
  let M := spectralProjection A hA S * spectralProjection B hB T
  let p := toEuclideanLin (spectralProjection A hA S)
  let f := toEuclideanLin (spectralProjection B hB T)
  obtain ⟨z, hz, hmax⟩ := matrix_norm_attains_unit M
  have hM (x) : toEuclideanLin M x = p (f x) := by
    simp [M, p, f, toEuclideanLin, toLpLin_mul_same]
  have hmax' : ‖p (f z)‖ = ‖M‖ := by simpa only [hM] using hmax
  have hbound : ‖p (f z)‖ ≤ ‖M‖ * ‖f z‖ := by
    have hh := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).le_opNorm (f z)
    change ‖toEuclideanLin M (f z)‖ ≤ _ at hh
    rw [hM, spectralProjection_idem, l2_opNorm_toEuclideanCLM] at hh
    exact hh
  have hle : ‖f z‖ ≤ 1 := by simpa [hz] using spectralProjection_apply_norm_le B hB T z
  have hnorm : ‖f z‖ = 1 := by nlinarith
  have hpy := spectralProjection_pythagoras B hB T z
  change ‖z‖ ^ 2 = ‖f z‖ ^ 2 + ‖z - f z‖ ^ 2 at hpy
  rw [hz, hnorm] at hpy
  have hzero : z - f z = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (z - f z)])
  have hfz : f z = z := (sub_eq_zero.mp hzero).symm
  exact ⟨z, hz, hfz, by simpa only [hfz] using hmax'⟩

/-- The three identities in (sing), for a unit norm-attainer of PF in ran F. -/
theorem spectral_projection_singular_equations (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    (hFz : toEuclideanLin (spectralProjection B hB T) z = z)
    (hmax : ‖toEuclideanLin (spectralProjection A hA S) z‖ =
      ‖spectralProjection A hA S * spectralProjection B hB T‖) :
    let p := toEuclideanLin (spectralProjection A hA S)
    let f := toEuclideanLin (spectralProjection B hB T)
    let q := ‖p z‖
    let y := z - p z
    f (p z) = ((q ^ 2 : ℝ) : ℂ) • z ∧
      (y - f y) - p (y - f y) = ((q ^ 2 : ℝ) : ℂ) • y ∧
      ‖y - f y‖ = q * ‖y‖ := by
  let p := toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (spectralProjection A hA S)
  let f := toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (spectralProjection B hB T)
  let q := ‖p z‖
  let y := z - p z
  have hfz : f z = z := hFz
  have hp : p.adjoint = p := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralProjection_isHermitian A hA S)
  have hf : f.adjoint = f := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralProjection_isHermitian B hB T)
  have hpId (x) : p (p x) = p x := spectralProjection_idem A hA S x
  have hfId (x) : f (f x) = f x := spectralProjection_idem B hB T x
  have hn : ‖p.comp f‖ = q := by
    change ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (spectralProjection A hA S) * toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (spectralProjection B hB T)‖ = q
    rw [← map_mul, l2_opNorm_toEuclideanCLM]
    exact hmax.symm
  have hnormal := norm_attainer_normal_equation (p.comp f) z hz (by
    change ‖p (f z)‖ = ‖p.comp f‖
    rw [hfz, hn])
  have hsing : f (p z) = ((q ^ 2 : ℝ) : ℂ) • z := by
    simpa only [adjoint_comp, hp, hf, ContinuousLinearMap.comp_apply, hfz, hpId, hn] using hnormal
  change f (p z) = ((q ^ 2 : ℝ) : ℂ) • z ∧
    (y - f y) - p (y - f y) = ((q ^ 2 : ℝ) : ℂ) • y ∧ ‖y - f y‖ = q * ‖y‖
  refine ⟨hsing, ?_, ?_⟩
  · dsimp only [y]
    simp only [map_sub, hfz, hpId, hsing, map_smul, smul_sub]
    module
  · have hpy := spectralProjection_pythagoras A hA S z
    have hfy := spectralProjection_pythagoras B hB T (p z)
    change ‖z‖ ^ 2 = q ^ 2 + ‖y‖ ^ 2 at hpy
    change q ^ 2 = ‖f (p z)‖ ^ 2 + ‖p z - f (p z)‖ ^ 2 at hfy
    have hrel : y - f y = -(p z - f (p z)) := by
      dsimp [y]
      rw [map_sub, hfz]
      abel
    rw [hrel, norm_neg]
    rw [hsing, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg q), hz, mul_one] at hfy
    rw [← hsing] at hfy
    rw [hz] at hpy
    have hsq : ‖p z - f (p z)‖ ^ 2 = (q * ‖y‖) ^ 2 := by nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

end Proof
