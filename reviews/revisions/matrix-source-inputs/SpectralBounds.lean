module

public import Proof.SpectralProjection
import Mathlib.Tactic

set_option linter.style.header false

/-! Eigenbasis bounds and the zero-component step for a new spectral group. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

theorem toEuclideanLin_eigenvectorBasis {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (k : Fin n) : toEuclideanLin M (hM.eigenvectorBasis k) =
      (hM.eigenvalues k : ℂ) • hM.eigenvectorBasis k := by
  have h := hM.mulVec_eigenvectorBasis k
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  change WithLp.toLp 2 (M *ᵥ WithLp.ofLp (hM.eigenvectorBasis k)) = _
  rw [h, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rfl

theorem inner_eigen (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (hM.eigenvectorBasis j) (toEuclideanLin M z) =
      (hM.eigenvalues j : ℂ) * inner ℂ (hM.eigenvectorBasis j) z := by
  exact inner_apply_eigen hM.eigenvectorBasis _ _ (toEuclideanLin_eigenvectorBasis hM) j z

/-- Apply M−cI without introducing a matrix scalar convention. -/
noncomputable def centeredApply (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toEuclideanLin M z - (c : ℂ) • z

theorem inner_centeredApply (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (c : ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (hM.eigenvectorBasis j) (centeredApply M c z) =
      ((hM.eigenvalues j - c : ℝ) : ℂ) * inner ℂ (hM.eigenvectorBasis j) z := by
  rw [centeredApply, inner_sub_right, inner_eigen, inner_smul_right]
  push_cast
  ring

/-- The projection supports precisely the chosen eigenvalue indices. -/
theorem spectralProjection_support (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (z : EuclideanSpace ℂ (Fin n))
    (hz : toEuclideanLin (spectralProjection M hM S) z = z) (j : Fin n)
    (hj : hM.eigenvalues j ∉ S) : inner ℂ (hM.eigenvectorBasis j) z = 0 := by
  have h := inner_spectralProjection M hM S j z
  rw [hz] at h
  simpa only [hj, ite_false, zero_mul] using h

theorem spectralProjection_apply_norm_le (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖toEuclideanLin (spectralProjection M hM S) z‖ ≤ ‖z‖ := by
  have h := spectralProjection_pythagoras M hM S z
  nlinarith [norm_nonneg z, norm_nonneg (toEuclideanLin (spectralProjection M hM S) z),
    sq_nonneg ‖z - toEuclideanLin (spectralProjection M hM S) z‖]

/-- Old spectral projections commute with the old operator. -/
theorem spectralProjection_commutes_apply (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    toEuclideanLin (spectralProjection M hM S) (toEuclideanLin M z) =
      toEuclideanLin M (toEuclideanLin (spectralProjection M hM S) z) := by
  classical
  apply ext_basis hM.eigenvectorBasis
  intro j
  rw [inner_spectralProjection, inner_eigen, inner_eigen, inner_spectralProjection]
  ring

/-- A spectral band gives an upper bound for the centered operator on its supported vectors. -/
theorem centeredApply_norm_le (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (c a : ℝ) (ha : 0 ≤ a) (z : EuclideanSpace ℂ (Fin n))
    (hband : ∀ j, inner ℂ (hM.eigenvectorBasis j) z ≠ 0 →
      |hM.eigenvalues j - c| ≤ a) :
    ‖centeredApply M c z‖ ≤ a * ‖z‖ := by
  have hsq : ‖centeredApply M c z‖ ^ 2 ≤ a ^ 2 * ‖z‖ ^ 2 := by
    rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right (centeredApply M c z),
      ← hM.eigenvectorBasis.sum_sq_norm_inner_right z,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [inner_centeredApply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hz : inner ℂ (hM.eigenvectorBasis j) z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hband j hz) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (centeredApply M c z), mul_nonneg ha (norm_nonneg z)]

/-- A spectral hole gives the matching lower bound. -/
theorem le_centeredApply_norm (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (c H : ℝ) (hH : 0 ≤ H) (z : EuclideanSpace ℂ (Fin n))
    (hgap : ∀ j, inner ℂ (hM.eigenvectorBasis j) z ≠ 0 →
      H ≤ |hM.eigenvalues j - c|) :
    H * ‖z‖ ≤ ‖centeredApply M c z‖ := by
  have hsq : H ^ 2 * ‖z‖ ^ 2 ≤ ‖centeredApply M c z‖ ^ 2 := by
    rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right (centeredApply M c z),
      ← hM.eigenvectorBasis.sum_sq_norm_inner_right z,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [inner_centeredApply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hz : inner ℂ (hM.eigenvectorBasis j) z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH (hgap j hz) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (centeredApply M c z), mul_nonneg hH (norm_nonneg z)]

/-- The zero old-complement case of the one-group estimate needs no norm-attaining minimizer. -/
theorem old_range_new_band_zero (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (S T : Set ℝ) (c a H : ℝ) (ha : 0 ≤ a) (hH : 0 ≤ H) (haH : a < H)
    (hgap : ∀ s ∈ S, H ≤ |s - c|) (hband : ∀ t ∈ T, |t - c| ≤ a)
    (hoff : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (z : EuclideanSpace ℂ (Fin n))
    (hpz : toEuclideanLin (spectralProjection A hA S) z = z)
    (hqz : toEuclideanLin (spectralProjection (A + V) (hA.add hV) T) z = z) : z = 0 := by
  classical
  let p := toEuclideanLin (spectralProjection A hA S)
  have hPV : p (toEuclideanLin V z) = 0 := by
    have h : toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (spectralProjection A hA S * V * spectralProjection A hA S) z = 0 := by
      rw [hoff, map_zero]
      rfl
    rw [map_mul, map_mul] at h
    change p (toEuclideanLin V (p z)) = 0 at h
    rw [hpz] at h
    exact h
  have hcenter : p (centeredApply (A + V) c z) = centeredApply A c z := by
    rw [centeredApply, map_sub, map_smul, map_add, LinearMap.add_apply, map_add]
    rw [spectralProjection_commutes_apply, hpz, hPV]
    simp [centeredApply]
  have hlow := le_centeredApply_norm A hA c H hH z (fun j hj =>
    hgap _ (by by_contra h; exact hj (spectralProjection_support A hA S z hpz j h)))
  have hupp := centeredApply_norm_le (A + V) (hA.add hV) c a ha z (fun j hj =>
    hband _ (by by_contra h; exact hj (spectralProjection_support (A + V) (hA.add hV) T z hqz j h)))
  have hnorm : ‖centeredApply A c z‖ ≤ a * ‖z‖ := by
    rw [← hcenter]
    exact (spectralProjection_apply_norm_le A hA S _).trans hupp
  have hz : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
  exact norm_eq_zero.mp hz

end Proof
