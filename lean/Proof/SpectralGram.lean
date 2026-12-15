module

public import Proof.SpectralBounds
public import Proof.OffDiagonal
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic

set_option linter.style.header false

/-! Real parts of the complex spectral Gram matrices and the two actual off-diagonal bounds. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def realGram (z : I → E) : Matrix I I ℝ :=
  fun i j => (inner ℂ (z i) (z j)).re

theorem realGram_posSemidef (z : I → E) : (realGram z).PosSemidef := by
  let := InnerProductSpace.complexToReal (G := E)
  exact Matrix.posSemidef_gram ℝ z

theorem realGram_sum_coeff (b : OrthonormalBasis J ℂ E) (z : I → E) :
    (∑ s, realGram (fun i => inner ℂ (b s) (z i))) = realGram z := by
  ext i j
  simp only [Matrix.sum_apply]
  change (∑ s, (inner ℂ (inner ℂ (b s) (z i)) (inner ℂ (b s) (z j))).re) = (inner ℂ (z i) (z j)).re
  simp_rw [RCLike.inner_apply']
  rw [← Complex.re_sum, ← b.sum_inner_mul_inner (z i) (z j)]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [inner_conj_symm (z i) (b s)]

theorem realGram_real_smul (d : I → ℝ) (z : I → E) :
    realGram (fun i => (d i : ℂ) • z i) =
      (fun i j => d i * d j) ⊙ realGram z := by
  ext i j
  change (inner ℂ ((d i : ℂ) • z i) ((d j : ℂ) • z j)).re =
    d i * d j * (inner ℂ (z i) (z j)).re
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- A family version of a squared norm bound, retaining every Gram entry. -/
theorem realGram_bound (y w : I → E) (α : ℝ)
    (hbound : ∀ c : I → ℝ, ‖∑ i, (c i : ℂ) • w i‖ ^ 2 ≤
      α * ‖∑ i, (c i : ℂ) • y i‖ ^ 2) :
    (α • realGram y - realGram w).PosSemidef := by
  let := InnerProductSpace.complexToReal (G := E)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact ((Matrix.isHermitian_gram ℝ y).smul (by simp [IsSelfAdjoint])).sub
      (Matrix.isHermitian_gram ℝ w)
  · intro c
    change 0 ≤ star c ⬝ᵥ (α • Matrix.gram ℝ y - Matrix.gram ℝ w) *ᵥ c
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      Matrix.star_dotProduct_gram_mulVec, Matrix.star_dotProduct_gram_mulVec,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (hbound c)

variable {n : ℕ}

/-- `PVP=0` is exactly the identity used to bound the first spectral row family. -/
theorem spectralProjection_offDiagonal_apply (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ)
    (hoff : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    toEuclideanLin (spectralProjection A hA S) (toEuclideanLin V z) =
      toEuclideanLin (spectralProjection A hA S)
        (toEuclideanLin V (z - toEuclideanLin (spectralProjection A hA S) z)) := by
  have h : toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (spectralProjection A hA S * V * spectralProjection A hA S) z = 0 := by
    rw [hoff, map_zero]
    rfl
  rw [map_mul, map_mul] at h
  change toEuclideanLin (spectralProjection A hA S)
    (toEuclideanLin V (toEuclideanLin (spectralProjection A hA S) z)) = 0 at h
  rw [map_sub, map_sub, h, sub_zero]

/-- The actual first Gram inequality, before expansion into old eigenvalue rows. -/
theorem spectralProjection_gram_bound (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ)
    (hoff : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (α : ℝ) (hα : ‖V‖ ^ 2 ≤ α) (z : I → EuclideanSpace ℂ (Fin n)) :
    (α • realGram (fun i => z i - toEuclideanLin (spectralProjection A hA S) (z i)) -
      realGram (fun i => toEuclideanLin (spectralProjection A hA S)
        (toEuclideanLin V (z i)))).PosSemidef := by
  apply realGram_bound
  intro c
  have heq : (∑ i, (c i : ℂ) • toEuclideanLin (spectralProjection A hA S)
      (toEuclideanLin V (z i))) =
      toEuclideanLin (spectralProjection A hA S)
        (toEuclideanLin V (∑ i, (c i : ℂ) • z i)) := by simp [map_sum]
  have hsub : (∑ i, (c i : ℂ) • (z i -
      toEuclideanLin (spectralProjection A hA S) (z i))) =
      (∑ i, (c i : ℂ) • z i) - toEuclideanLin (spectralProjection A hA S)
        (∑ i, (c i : ℂ) • z i) := by simp [smul_sub, Finset.sum_sub_distrib, map_sum]
  rw [heq, hsub, spectralProjection_offDiagonal_apply A V hA S hoff]
  have hc := spectralProjection_apply_norm_le A hA S
    (toEuclideanLin V ((∑ i, (c i : ℂ) • z i) -
      toEuclideanLin (spectralProjection A hA S) (∑ i, (c i : ℂ) • z i)))
  have hv := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) V).le_opNorm
    ((∑ i, (c i : ℂ) • z i) -
      toEuclideanLin (spectralProjection A hA S) (∑ i, (c i : ℂ) • z i))
  rw [l2_opNorm_toEuclideanCLM] at hv
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hc.trans hv) 2
  rw [mul_pow] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _))

/-- Both source Gram inequalities follow by complementing the old spectral set. -/
theorem spectralProjection_two_gram_bounds (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (α : ℝ) (hα : ‖V‖ ^ 2 ≤ α) (z : I → EuclideanSpace ℂ (Fin n)) :
    (α • realGram (fun i => z i - toEuclideanLin (spectralProjection A hA S) (z i)) -
      realGram (fun i => toEuclideanLin (spectralProjection A hA S)
        (toEuclideanLin V (z i)))).PosSemidef ∧
    (α • realGram (fun i => toEuclideanLin (spectralProjection A hA S) (z i)) -
      realGram (fun i => toEuclideanLin V (z i) -
        toEuclideanLin (spectralProjection A hA S) (toEuclideanLin V (z i)))).PosSemidef := by
  refine ⟨spectralProjection_gram_bound A V hA S h₀ α hα z, ?_⟩
  have hcomp : spectralProjection A hA Sᶜ * V * spectralProjection A hA Sᶜ = 0 := by
    simpa [spectralProjection_compl] using h₁
  have h := spectralProjection_gram_bound A V hA Sᶜ hcomp α hα z
  simpa [spectralProjection_compl, map_sub, map_one, LinearMap.sub_apply] using h

end Proof
