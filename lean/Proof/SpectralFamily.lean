module

public import Proof.CanonicalDistribution
import Mathlib.Tactic

set_option linter.style.header false

/-! Orthogonality and finite Hilbert direct sums for the Section 6 group tails. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pythagoras for a finite orthogonal family. -/
theorem orthogonal_family_norm_sq (x : I → E)
    (horth : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) :
    ‖∑ i, x i‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  have he : inner ℂ (∑ i, x i) (∑ i, x i) = ∑ i, inner ℂ (x i) (x i) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact horth i j (Ne.symm hji)
    · simp
  have hh := congrArg Complex.re he
  change (inner ℂ (∑ i, x i) (∑ i, x i)).re = _ at hh
  rw [show (∑ i, inner ℂ (x i) (x i)).re = ∑ i, (inner ℂ (x i) (x i)).re from
    map_sum Complex.reAddGroupHom _ _] at hh
  simpa only [complex_re_inner_self] using hh

noncomputable def familyNorm (x : I → E) : ℝ := ‖(WithLp.toLp 2 x : PiLp 2 (fun _ : I => E))‖

theorem familyNorm_sq (x : I → E) : familyNorm x ^ 2 = ∑ i, ‖x i‖ ^ 2 := by
  exact PiLp.norm_sq_eq_of_L2 _ _

theorem familyNorm_nonneg (x : I → E) : 0 ≤ familyNorm x := norm_nonneg _

theorem familyNorm_add (x y : I → E) : familyNorm (fun i => x i + y i) ≤
    familyNorm x + familyNorm y := by
  exact norm_add_le (WithLp.toLp 2 x : PiLp 2 (fun _ : I => E)) (WithLp.toLp 2 y)

theorem familyNorm_pointwise_bound (x y : I → E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ‖x i‖ ≤ C * ‖y i‖) : familyNorm x ≤ C * familyNorm y := by
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
  simp_rw [mul_pow] at hs
  rw [← Finset.mul_sum, ← familyNorm_sq, ← familyNorm_sq] at hs
  apply (sq_le_sq₀ (familyNorm_nonneg x) (mul_nonneg hC (familyNorm_nonneg y))).mp
  simpa only [mul_pow] using hs

variable {n : ℕ}

/-- Disjoint spectral supports are orthogonal, also after any spectral cutoff of B. -/
theorem spectral_family_orthogonal (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (bands : I → Set ℝ) (hdisj : ∀ i j, i ≠ j → Disjoint (bands i) (bands j))
    (x : I → EuclideanSpace ℂ (Fin n))
    (hsupp : ∀ i, toEuclideanLin (spectralProjection B hB (bands i)) (x i) = x i)
    (J : Set ℝ) (i j : I) (hij : i ≠ j) :
    inner ℂ (toEuclideanLin (spectralProjection B hB J) (x i))
      (toEuclideanLin (spectralProjection B hB J) (x j)) = 0 := by
  rw [← hB.eigenvectorBasis.sum_inner_mul_inner]
  apply Finset.sum_eq_zero
  intro k _
  rw [← inner_conj_symm (toEuclideanLin (spectralProjection B hB J) (x i)),
    inner_spectralProjection, inner_spectralProjection]
  by_cases hi : hB.eigenvalues k ∈ bands i
  · have hj : hB.eigenvalues k ∉ bands j := fun hj => Set.disjoint_left.mp (hdisj i j hij) hi hj
    rw [spectralProjection_support B hB _ _ (hsupp j) k hj]
    simp
  · rw [spectralProjection_support B hB _ _ (hsupp i) k hi]
    simp

/-- The group cutoffs have exactly the squared mass of the cutoff of their sum. -/
theorem spectral_family_cutoff_mass (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (bands : I → Set ℝ) (hdisj : ∀ i j, i ≠ j → Disjoint (bands i) (bands j))
    (x : I → EuclideanSpace ℂ (Fin n))
    (hsupp : ∀ i, toEuclideanLin (spectralProjection B hB (bands i)) (x i) = x i)
    (J : Set ℝ) :
    familyNorm (fun i => toEuclideanLin (spectralProjection B hB J) (x i)) =
      ‖toEuclideanLin (spectralProjection B hB J) (∑ i, x i)‖ := by
  apply (sq_eq_sq₀ (familyNorm_nonneg _) (norm_nonneg _)).mp
  rw [familyNorm_sq, map_sum, orthogonal_family_norm_sq]
  exact spectral_family_orthogonal B hB bands hdisj x hsupp J

end Proof
