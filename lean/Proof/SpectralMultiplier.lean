module

public import Proof.SpectralSigned
import Mathlib.Tactic

set_option linter.style.header false

/-! Real diagonal spectral multipliers and their quadratic-form bounds. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

noncomputable def spectralMultiplier (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun j => (f j : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

theorem spectralMultiplier_eigenvector (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) (j : Fin n) :
    toEuclideanLin (spectralMultiplier A hA f) (hA.eigenvectorBasis j) =
      (f j : ℂ) • hA.eigenvectorBasis j := by
  change WithLp.toLp 2 (spectralMultiplier A hA f *ᵥ
    WithLp.ofLp (hA.eigenvectorBasis j)) = _
  rw [spectralMultiplier, ← mulVec_mulVec, ← mulVec_mulVec,
    IsHermitian.star_eigenvectorUnitary_mulVec, diagonal_mulVec_single, mul_one,
    show (Pi.single j (f j : ℂ) : Fin n → ℂ) = (f j : ℂ) • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one],
    mulVec_smul, IsHermitian.eigenvectorUnitary_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp]

theorem inner_spectralMultiplier (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (hA.eigenvectorBasis j) (toEuclideanLin (spectralMultiplier A hA f) z) =
      (f j : ℂ) * inner ℂ (hA.eigenvectorBasis j) z :=
  inner_apply_eigen hA.eigenvectorBasis _ _ (spectralMultiplier_eigenvector A hA f) j z

theorem spectralMultiplier_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) : (spectralMultiplier A hA f).IsHermitian := by
  apply Matrix.isHermitian_mul_mul_conjTranspose
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro j
  simp [IsSelfAdjoint]

/-- The real quadratic form is the eigenbasis weighted squared norm. -/
theorem spectralMultiplier_quadratic (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ z (toEuclideanLin (spectralMultiplier A hA f) z)).re =
      ∑ j, f j * ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2 := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner z
    (toEuclideanLin (spectralMultiplier A hA f) z), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_spectralMultiplier, ← inner_conj_symm z (hA.eigenvectorBasis j)]
  let a := inner ℂ (hA.eigenvectorBasis j) z
  change (starRingEnd ℂ a * ((f j : ℂ) * a)).re = f j * ‖a‖ ^ 2
  calc
    _ = ((f j : ℂ) * (starRingEnd ℂ a * a)).re := congrArg Complex.re (by ring)
    _ = _ := by
      rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K]
      change ((f j : ℂ) * (‖a‖ : ℂ) ^ 2).re = f j * ‖a‖ ^ 2
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem spectralMultiplier_quadratic_le (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) (b : ℝ) (hf : ∀ j, f j ≤ b) (z : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ z (toEuclideanLin (spectralMultiplier A hA f) z)).re ≤ b * ‖z‖ ^ 2 := by
  rw [spectralMultiplier_quadratic, ← hA.eigenvectorBasis.sum_sq_norm_inner_right z,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hf j) (sq_nonneg _)

theorem le_spectralMultiplier_quadratic (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (f : Fin n → ℝ) (b : ℝ) (hf : ∀ j, b ≤ f j) (z : EuclideanSpace ℂ (Fin n)) :
    b * ‖z‖ ^ 2 ≤ (inner ℂ z (toEuclideanLin (spectralMultiplier A hA f) z)).re := by
  rw [spectralMultiplier_quadratic, ← hA.eigenvectorBasis.sum_sq_norm_inner_right z,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hf j) (sq_nonneg _)

/-- Only coefficients actually present in z need satisfy the multiplier bound. -/
theorem spectralMultiplier_quadratic_le_support (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (f : Fin n → ℝ) (b : ℝ) (z : EuclideanSpace ℂ (Fin n))
    (hf : ∀ j, inner ℂ (hA.eigenvectorBasis j) z ≠ 0 → f j ≤ b) :
    (inner ℂ z (toEuclideanLin (spectralMultiplier A hA f) z)).re ≤ b * ‖z‖ ^ 2 := by
  rw [spectralMultiplier_quadratic, ← hA.eigenvectorBasis.sum_sq_norm_inner_right z,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : inner ℂ (hA.eigenvectorBasis j) z = 0
  · simp [hj]
  · exact mul_le_mul_of_nonneg_right (hf j hj) (sq_nonneg _)

theorem le_spectralMultiplier_quadratic_support (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (f : Fin n → ℝ) (b : ℝ) (z : EuclideanSpace ℂ (Fin n))
    (hf : ∀ j, inner ℂ (hA.eigenvectorBasis j) z ≠ 0 → b ≤ f j) :
    b * ‖z‖ ^ 2 ≤ (inner ℂ z (toEuclideanLin (spectralMultiplier A hA f) z)).re := by
  rw [spectralMultiplier_quadratic, ← hA.eigenvectorBasis.sum_sq_norm_inner_right z,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : inner ℂ (hA.eigenvectorBasis j) z = 0
  · simp [hj]
  · exact mul_le_mul_of_nonneg_right (hf j hj) (sq_nonneg _)

end Proof
