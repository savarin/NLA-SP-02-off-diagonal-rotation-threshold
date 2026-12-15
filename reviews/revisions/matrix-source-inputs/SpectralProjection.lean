module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.Defs
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-! Spectral-projection coefficients and orthogonality, reused from SP-01. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

theorem inner_basis_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (c : ι → ℂ) (i : ι) :
    inner ℂ (b i) (∑ j, c j • b j) = c i := by
  classical
  simp [inner_sum, inner_smul_right, b.inner_eq_ite]

theorem inner_apply_eigen {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (χ : ι → ℂ)
    (hT : ∀ k, T (b k) = χ k • b k) (j : ι) (z : E) :
    inner ℂ (b j) (T z) = χ j * inner ℂ (b j) z := by
  conv_lhs => rw [← b.sum_repr' z]
  rw [map_sum]
  simp_rw [map_smul, hT, smul_smul]
  rw [inner_basis_sum b (fun k => inner ℂ (b k) z * χ k) j]
  ring

open scoped Classical in
theorem spectralProjection_eigenvector (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (j : Fin n) :
    toEuclideanLin (spectralProjection M hM S) (hM.eigenvectorBasis j) =
      (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) • hM.eigenvectorBasis j := by
  change WithLp.toLp 2 (spectralProjection M hM S *ᵥ WithLp.ofLp (hM.eigenvectorBasis j)) = _
  rw [spectralProjection, ← mulVec_mulVec, ← mulVec_mulVec,
    IsHermitian.star_eigenvectorUnitary_mulVec, diagonal_mulVec_single, mul_one,
    show (Pi.single j (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) : Fin n → ℂ) =
      (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) • Pi.single j 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one],
    mulVec_smul, IsHermitian.eigenvectorUnitary_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp]

open scoped Classical in
theorem inner_spectralProjection (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (hM.eigenvectorBasis j) (toEuclideanLin (spectralProjection M hM S) z) =
      (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) * inner ℂ (hM.eigenvectorBasis j) z :=
  inner_apply_eigen hM.eigenvectorBasis _ _ (spectralProjection_eigenvector M hM S) j z

theorem ext_basis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) {x y : E} (h : ∀ i, inner ℂ (b i) x = inner ℂ (b i) y) :
    x = y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp_rw [h]

section Projections

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : OrthonormalBasis ι ℂ E) {T : E →ₗ[ℂ] E} {χ : ι → ℂ} (hχ : ∀ j, χ j = 0 ∨ χ j = 1)
  (hT : ∀ j z, inner ℂ (b j) (T z) = χ j * inner ℂ (b j) z)
include hχ hT

theorem proj_pythagoras (z : E) : ‖z‖ ^ 2 = ‖T z‖ ^ 2 + ‖z - T z‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right z, ← b.sum_sq_norm_inner_right (T z),
    ← b.sum_sq_norm_inner_right (z - T z), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right, hT]
  rcases hχ j with h | h <;> simp [h]

theorem proj_orthogonal (z w : E) : inner ℂ (z - T z) (T w) = 0 := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← inner_conj_symm (z - T z), inner_sub_right, hT, hT]
  rcases hχ j with h | h <;> simp [h]

theorem proj_idem (z : E) : T (T z) = T z :=
  ext_basis b fun j => by
    rw [hT, hT]
    rcases hχ j with h | h <;> simp [h]

end Projections

open scoped Classical in
theorem indicator_cases (p : Prop) :
    (if p then (1 : ℂ) else 0) = 0 ∨ (if p then (1 : ℂ) else 0) = 1 := by
  by_cases h : p <;> simp [h]


/-- Pythagoras for the spectral projection and its complement. -/
theorem spectralProjection_pythagoras (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    ‖z‖ ^ 2 = ‖toEuclideanLin (spectralProjection A hA S) z‖ ^ 2 +
      ‖z - toEuclideanLin (spectralProjection A hA S) z‖ ^ 2 := by
  classical
  exact proj_pythagoras hA.eigenvectorBasis (fun j => indicator_cases _) 
    (inner_spectralProjection A hA S) z

/-- Idempotence in the Euclidean-space representation. -/
theorem spectralProjection_idem (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    toEuclideanLin (spectralProjection A hA S)
      (toEuclideanLin (spectralProjection A hA S) z) =
      toEuclideanLin (spectralProjection A hA S) z := by
  classical
  exact proj_idem hA.eigenvectorBasis (fun j => indicator_cases _)
    (inner_spectralProjection A hA S) z

/-- Spectral projections are contractions, including in dimension zero. -/
theorem spectralProjection_norm_le (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) : ‖spectralProjection A hA S‖ ≤ 1 := by
  classical
  simp only [spectralProjection, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  by_cases hi : hA.eigenvalues i ∈ S <;> simp [hi]

/-- A nonzero spectral projection has norm one, independently of eigenvalue ordering. -/
theorem spectralProjection_norm_of_mem (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) (j : Fin n) (hj : hA.eigenvalues j ∈ S) :
    ‖spectralProjection A hA S‖ = 1 := by
  classical
  simp only [spectralProjection, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hi : hA.eigenvalues i ∈ S <;> simp [hi]
  · refine le_trans ?_ (norm_le_pi_norm _ j)
    simp [hj]

/-- Complementing the set complements the projection. -/
theorem spectralProjection_compl (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) :
    spectralProjection A hA Sᶜ = 1 - spectralProjection A hA S := by
  classical
  apply toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro z
  apply ext_basis hA.eigenvectorBasis
  intro j
  change inner ℂ (hA.eigenvectorBasis j)
    (toEuclideanLin (spectralProjection A hA Sᶜ) z) = _
  rw [map_sub, map_one, sub_apply, one_apply_eq_self,
    inner_sub_right, inner_spectralProjection]
  change _ = inner ℂ (hA.eigenvectorBasis j) z -
    inner ℂ (hA.eigenvectorBasis j) (toEuclideanLin (spectralProjection A hA S) z)
  rw [inner_spectralProjection]
  by_cases hj : hA.eigenvalues j ∈ S <;> simp [hj]

end Proof
