module

public import Proof.Rescale
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic

set_option linter.style.header false

/-! The manuscript's scaled two-dimensional endpoint example. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

theorem diagonal_basisFun (f : Fin n → ℂ) (j : Fin n) :
    toEuclideanLin (diagonal f) (EuclideanSpace.basisFun (Fin n) ℂ j) =
      f j • EuclideanSpace.basisFun (Fin n) ℂ j := by
  rw [EuclideanSpace.basisFun_apply]
  change WithLp.toLp 2 (diagonal f *ᵥ Pi.single j 1) = _
  rw [diagonal_mulVec_single, mul_one]
  rw [show (Pi.single j (f j) : Fin n → ℂ) = f j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], WithLp.toLp_smul]
  rfl

theorem spectralProjection_real_diagonal (f : Fin n → ℝ)
    (hD : (diagonal (fun j => (f j : ℂ))).IsHermitian) (S : Set ℝ) :
    spectralProjection (diagonal (fun j => (f j : ℂ))) hD S =
      diagonal (fun j => if f j ∈ S then (1 : ℂ) else 0) := by
  apply toEuclideanLin.injective
  apply (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.ext
  intro j
  change toEuclideanLin (spectralProjection _ hD S) (EuclideanSpace.basisFun (Fin n) ℂ j) =
    toEuclideanLin (diagonal (fun j => if f j ∈ S then (1 : ℂ) else 0))
      (EuclideanSpace.basisFun (Fin n) ℂ j)
  rw [spectralProjection_of_eigenvector _ hD S (f j) _ (diagonal_basisFun _ j), diagonal_basisFun]

/-- The old diagonal matrix and the off-diagonal perturbation are Hermitian. -/
theorem sharpA_hermitian (d : ℝ) : (sharpA d).IsHermitian := by
  apply isHermitian_diagonal_iff.mpr
  intro j
  fin_cases j <;> simp [IsSelfAdjoint]

theorem sharpV_hermitian (d : ℝ) : (sharpV d).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sharpV, conjTranspose_apply]

theorem sharpA_spectrum (d : ℝ) : spectrum ℝ (sharpA d) = ({0} : Set ℝ) ∪ {d} := by
  ext s
  rw [← spectrum.algebraMap_mem_iff ℂ]
  rw [sharpA, spectrum_diagonal]
  simp [sharpA, Set.mem_range, Fin.exists_fin_two, eq_comm]

theorem sharp_projection (d : ℝ) (hd : 0 < d) :
    spectralProjection (sharpA d) (sharpA_hermitian d) {0} = diagonal ![1, 0] := by
  have heq : sharpA d = diagonal (fun j => ((![0, d] : Fin 2 → ℝ) j : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hD : (diagonal (fun j => ((![0, d] : Fin 2 → ℝ) j : ℂ))).IsHermitian := by
    simpa only [← heq] using sharpA_hermitian d
  have h := spectralProjection_real_diagonal (![0, d] : Fin 2 → ℝ) hD {0}
  have hp := spectralProjection_congr _ _ (sharpA_hermitian d) hD heq {0}
  rw [hp, h]
  congr 1
  funext j
  fin_cases j <;> simp [hd.ne']

theorem sharpV_square (d : ℝ) :
    star (sharpV d) * sharpV d = ((((Real.sqrt 3 / 2) * d) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [show star (sharpV d) = sharpV d from (sharpV_hermitian d).eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sharpV, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals push_cast; ring

theorem sharpV_norm (d : ℝ) (hd : 0 < d) : ‖sharpV d‖ = (Real.sqrt 3 / 2) * d := by
  have hc : 0 < (Real.sqrt 3 / 2) * d := mul_pos (by positivity) hd
  have h := CStarRing.norm_star_mul_self (x := sharpV d)
  rw [sharpV_square, norm_smul, norm_one, mul_one] at h
  have hnorm : ‖((((Real.sqrt 3 / 2) * d) ^ 2 : ℝ) : ℂ)‖ = (((Real.sqrt 3 / 2) * d) ^ 2) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hnorm] at h
  nlinarith [norm_nonneg (sharpV d)]

/-- Direct characteristic-polynomial calculation: the two new eigenvalues are −d/2 and 3d/2. -/
theorem sharpB_charpoly_eval (d r : ℝ) :
    (sharpA d + sharpV d).charpoly.eval (r : ℂ) = (((r + d / 2) * (r - 3 * d / 2) : ℝ) : ℂ) := by
  rw [Matrix.charpoly_fin_two]
  simp [sharpA, sharpV, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
  have hs : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  push_cast
  linear_combination -(d : ℂ) ^ 2 / 4 * hs

theorem sharpB_projection_zero (d : ℝ) (hd : 0 < d) :
    spectralProjection (sharpA d + sharpV d) ((sharpA_hermitian d).add (sharpV_hermitian d))
      (openNeighborhood {0} (d / 2)) = 0 := by
  let hB := (sharpA_hermitian d).add (sharpV_hermitian d)
  have hmiss (j : Fin 2) : hB.eigenvalues j ∉ openNeighborhood {0} (d / 2) := by
    have hs := hB.eigenvalues_mem_spectrum_real j
    rw [← spectrum.algebraMap_mem_iff ℂ, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot] at hs
    change (sharpA d + sharpV d).charpoly.eval (hB.eigenvalues j : ℂ) = 0 at hs
    rw [sharpB_charpoly_eval] at hs
    have hs' : (hB.eigenvalues j + d / 2) * (hB.eigenvalues j - 3 * d / 2) = 0 := by
      exact_mod_cast hs
    rcases mul_eq_zero.mp hs' with h | h
    · have heq : hB.eigenvalues j = -(d / 2) := by linarith
      rintro ⟨s, hs, hlt⟩
      rw [Set.mem_singleton_iff.mp hs, sub_zero, heq, abs_neg, abs_of_pos (half_pos hd)] at hlt
      exact (lt_irrefl _) hlt
    · have heq : hB.eigenvalues j = 3 * d / 2 := by linarith
      rintro ⟨s, hs, hlt⟩
      rw [Set.mem_singleton_iff.mp hs, sub_zero, heq, abs_of_pos (by linarith)] at hlt
      linarith
  simp only [spectralProjection, hmiss, ite_false, diagonal_zero, mul_zero, zero_mul]

/-- The scaled endpoint example has both diagonal perturbation blocks zero and projection gap one. -/
theorem off_diagonal_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (hA : (sharpA d).IsHermitian) (hV : (sharpV d).IsHermitian),
      Set.range hA.eigenvalues = ({0} : Set ℝ) ∪ {d} ∧
      (∀ s ∈ ({0} : Set ℝ), ∀ t ∈ ({d} : Set ℝ), d ≤ |s - t|) ∧
      spectralProjection (sharpA d) hA {0} * sharpV d * spectralProjection (sharpA d) hA {0} = 0 ∧
      (1 - spectralProjection (sharpA d) hA {0}) * sharpV d *
        (1 - spectralProjection (sharpA d) hA {0}) = 0 ∧
      ‖sharpV d‖ = (Real.sqrt 3 / 2) * d ∧
      spectralProjection (sharpA d + sharpV d) (hA.add hV) (openNeighborhood {0} (d / 2)) = 0 ∧
      ‖spectralProjection (sharpA d) hA {0} -
        spectralProjection (sharpA d + sharpV d) (hA.add hV) (openNeighborhood {0} (d / 2))‖ = 1 := by
  refine ⟨sharpA_hermitian d, sharpV_hermitian d, ?_, ?_, ?_, ?_, sharpV_norm d hd,
    sharpB_projection_zero d hd, ?_⟩
  · rw [← (sharpA_hermitian d).spectrum_real_eq_range_eigenvalues, sharpA_spectrum]
  · intro s hs t ht
    rw [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp ht, zero_sub, abs_neg, abs_of_pos hd]
  · rw [sharp_projection d hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sharpV, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [sharp_projection d hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sharpV, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [sharpB_projection_zero d hd, sub_zero]
    have hz : 0 ∈ Set.range (sharpA_hermitian d).eigenvalues := by
      rw [← (sharpA_hermitian d).spectrum_real_eq_range_eigenvalues, sharpA_spectrum]
      exact Or.inl rfl
    obtain ⟨j, hj⟩ := hz
    exact spectralProjection_norm_of_mem _ _ {0} j hj

end Proof
