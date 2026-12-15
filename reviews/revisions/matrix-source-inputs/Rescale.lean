module

public import Proof.GroupLocalization
import Mathlib.Tactic

set_option linter.style.header false

/-! Spectral projections under a positive rescaling, without assumptions on eigenvalue ordering. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Every eigenvector has the expected spectral projection, including repeated eigenvalues. -/
theorem spectralProjection_of_eigenvector (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (lam : ℝ) (z : EuclideanSpace ℂ (Fin n))
    (hz : toEuclideanLin M z = (lam : ℂ) • z) :
    toEuclideanLin (spectralProjection M hM S) z = (if lam ∈ S then (1 : ℂ) else 0) • z := by
  apply ext_basis hM.eigenvectorBasis
  intro j
  rw [inner_spectralProjection, inner_smul_right]
  by_cases hj : hM.eigenvalues j = lam
  · simp only [hj]
  · have h := congrArg (inner ℂ (hM.eigenvectorBasis j)) hz
    rw [inner_eigen, inner_smul_right] at h
    have hne : (hM.eigenvalues j : ℂ) ≠ (lam : ℂ) := by exact_mod_cast hj
    have hc : inner ℂ (hM.eigenvectorBasis j) z = 0 := by
      by_contra hc
      exact hne (mul_right_cancel₀ hc h)
    simp [hc]

/-- A finite orthonormal eigenbasis accounts for every Hermitian eigenvalue. -/
theorem eigenvalue_mem_range_of_basis (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (lam : Fin n → ℝ)
    (hb : ∀ j, toEuclideanLin M (b j) = (lam j : ℂ) • b j) (k : Fin n) :
    ∃ j, hM.eigenvalues k = lam j := by
  have hnonzero : hM.eigenvectorBasis k ≠ 0 := by
    intro hz
    have h := hM.eigenvectorBasis.orthonormal.1 k
    rw [hz] at h
    simp at h
  have hex : ∃ j, inner ℂ (b j) (hM.eigenvectorBasis k) ≠ 0 := by
    by_contra h
    push Not at h
    apply hnonzero
    apply ext_basis b
    intro j
    rw [h j, inner_zero_right]
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, ?_⟩
  have h := congrArg (inner ℂ (b j)) (toEuclideanLin_eigenvectorBasis hM k)
  rw [inner_apply_eigen b _ _ hb, inner_smul_right] at h
  have hc := mul_right_cancel₀ hj h
  exact_mod_cast hc.symm

theorem real_smul_isHermitian (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]
  simp

theorem toEuclideanLin_real_smul_eigen (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (c : ℝ) (j : Fin n) :
    toEuclideanLin ((c : ℂ) • A) (hA.eigenvectorBasis j) =
      ((c * hA.eigenvalues j : ℝ) : ℂ) • hA.eigenvectorBasis j := by
  rw [map_smul, LinearMap.smul_apply, toEuclideanLin_eigenvectorBasis, smul_smul]
  push_cast
  rfl

/-- Scaling the operator pulls the selected set back by the same real scalar. -/
theorem spectralProjection_real_smul (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (c : ℝ) (hC : ((c : ℂ) • A).IsHermitian) (S : Set ℝ) :
    spectralProjection ((c : ℂ) • A) hC S = spectralProjection A hA {t | c * t ∈ S} := by
  have hop : toEuclideanLin (spectralProjection ((c : ℂ) • A) hC S) =
      toEuclideanLin (spectralProjection A hA {t | c * t ∈ S}) := by
    apply hA.eigenvectorBasis.toBasis.ext
    intro j
    change toEuclideanLin (spectralProjection ((c : ℂ) • A) hC S) (hA.eigenvectorBasis j) =
      toEuclideanLin (spectralProjection A hA {t | c * t ∈ S}) (hA.eigenvectorBasis j)
    rw [spectralProjection_of_eigenvector _ hC S (c * hA.eigenvalues j) _
      (toEuclideanLin_real_smul_eigen A hA c j), spectralProjection_eigenvector]
    rfl
  apply toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro z
  exact congrArg (fun L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) => L z) hop

/-- Rescale a set by dividing each real point by d. -/
noncomputable def rescaleSet (S : Set ℝ) (d : ℝ) : Set ℝ := (fun s => s / d) '' S

theorem rescaleSet_preimage (S : Set ℝ) (d : ℝ) (hd : d ≠ 0) :
    {t | (1 / d) * t ∈ rescaleSet S d} = S := by
  ext t
  constructor
  · rintro ⟨s, hs, heq⟩
    have hst : s = t := by
      apply (div_left_inj₀ hd).mp
      simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using heq
    simpa [hst] using hs
  · intro ht
    exact ⟨t, ht, by ring⟩

theorem spectralProjection_rescale (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (d : ℝ) (hd : 0 < d)
    (hC : (((1 / d : ℝ) : ℂ) • A).IsHermitian) :
    spectralProjection (((1 / d : ℝ) : ℂ) • A) hC (rescaleSet S d) = spectralProjection A hA S := by
  rw [spectralProjection_real_smul, rescaleSet_preimage S d hd.ne']

theorem rescale_neighborhood_preimage (S : Set ℝ) (d : ℝ) (hd : 0 < d) :
    {t | (1 / d) * t ∈ openNeighborhood (rescaleSet S d) (1 / 2)} =
      openNeighborhood S (d / 2) := by
  ext t
  constructor
  · rintro ⟨u, ⟨s, hs, rfl⟩, hdist⟩
    refine ⟨s, hs, ?_⟩
    have heq : (1 / d) * t - s / d = (t - s) / d := by ring
    rw [heq, abs_div, abs_of_pos hd, div_lt_iff₀ hd] at hdist
    linarith
  · rintro ⟨s, hs, hdist⟩
    refine ⟨s / d, ⟨s, hs, rfl⟩, ?_⟩
    have heq : (1 / d) * t - s / d = (t - s) / d := by ring
    rw [heq, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    linarith

/-- Equality of the matrix transports the spectral projection independently of proof witnesses. -/
theorem spectralProjection_congr (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (S : Set ℝ) :
    spectralProjection A hA S = spectralProjection B hB S := by
  subst B
  rfl

end Proof
