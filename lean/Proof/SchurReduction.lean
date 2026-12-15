module

public import Proof.SchurOperator
import Mathlib.Tactic

set_option linter.style.header false

/-! Eliminate the old complementary block in a perturbed eigenvector equation. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

noncomputable def schurInverse (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  spectralMultiplier A hA (fun j => if hA.eigenvalues j ∈ S then 0 else 1 / (hA.eigenvalues j - t))

noncomputable def spectralSchur (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (t : ℝ) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  schurOperator (toEuclideanLin (spectralProjection A hA S))
    (toEuclideanLin (spectralMultiplier A hA (fun j => hA.eigenvalues j - t)))
    (toEuclideanLin V) (toEuclideanLin (schurInverse A hA S t))

theorem spectralSchur_symmetric (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (S : Set ℝ) (t : ℝ) : (spectralSchur A V hA S t).IsSymmetric := by
  apply schurOperator_symmetric
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralProjection_isHermitian A hA S)
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralMultiplier_isHermitian A hA _)
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hV
  · exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralMultiplier_isHermitian A hA _)

theorem zero_block_apply (P V : Matrix (Fin n) (Fin n) ℂ) (h : P * V * P = 0)
    (z : EuclideanSpace ℂ (Fin n)) :
    toEuclideanLin P (toEuclideanLin V (toEuclideanLin P z)) = 0 := by
  have hh : toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (P * V * P) z = 0 := by
    rw [h, map_zero]
    rfl
  rw [map_mul, map_mul] at hh
  exact hh

/-- The inverse complementary block reconstructs minus the complementary eigenvector component. -/
theorem schur_inverse_eigenvector (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) (t : ℝ)
    (hne : ∀ j, hA.eigenvalues j ≠ t)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (z : EuclideanSpace ℂ (Fin n)) (heig : toEuclideanLin (A + V) z = (t : ℂ) • z) :
    toEuclideanLin (schurInverse A hA S t)
      (toEuclideanLin V (toEuclideanLin (spectralProjection A hA S) z)) =
      -(z - toEuclideanLin (spectralProjection A hA S) z) := by
  have h₁c : spectralProjection A hA Sᶜ * V * spectralProjection A hA Sᶜ = 0 := by
    simpa [spectralProjection_compl] using h₁
  have hqz : toEuclideanLin (spectralProjection A hA Sᶜ) z =
      z - toEuclideanLin (spectralProjection A hA S) z := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (spectralProjection A hA Sᶜ) z = _
    rw [spectralProjection_compl, map_sub, map_one]
    rfl
  have hq := spectralProjection_offDiagonal_apply A V hA Sᶜ h₁c z
  rw [hqz, sub_sub_cancel] at hq
  apply ext_basis hA.eigenvectorBasis
  intro j
  change inner ℂ (hA.eigenvectorBasis j)
    (toEuclideanLin (spectralMultiplier A hA _) _) = _
  rw [inner_spectralMultiplier, inner_neg_right, inner_sub_right, inner_spectralProjection]
  by_cases hj : hA.eigenvalues j ∈ S
  · simp [hj]
  · have hvj := congrArg (inner ℂ (hA.eigenvectorBasis j)) hq
    simp only [inner_spectralProjection, Set.mem_compl_iff, hj, not_false_eq_true,
      ite_true, one_mul] at hvj
    have hrow := inner_perturbation_eigenfamily A V hA (fun _ : Unit => z) (fun _ => t)
      (fun _ => heig) j ()
    rw [← hvj, hrow]
    simp only [hj, ite_false, zero_mul, sub_zero]
    have hd : ((hA.eigenvalues j - t : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr (hne j)
    push_cast at hd ⊢
    field_simp [hd]
    ring

/-- Every perturbed eigenvector away from the old spectrum gives a Schur-kernel vector. -/
theorem spectralSchur_eigenvector_kernel (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) (t : ℝ)
    (hne : ∀ j, hA.eigenvalues j ≠ t)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (z : EuclideanSpace ℂ (Fin n)) (heig : toEuclideanLin (A + V) z = (t : ℂ) • z) :
    spectralSchur A V hA S t (toEuclideanLin (spectralProjection A hA S) z) = 0 := by
  let p := toEuclideanLin (spectralProjection A hA S)
  let v := toEuclideanLin V
  let d := toEuclideanLin (spectralMultiplier A hA (fun j => hA.eigenvalues j - t))
  have hp : p (p z) = p z := spectralProjection_idem A hA S z
  have hvp : p (v (p z)) = 0 := zero_block_apply _ _ h₀ z
  have hr := schur_inverse_eigenvector A V hA S t hne h₁ z heig
  change p (d (p (p z))) - p (v (toEuclideanLin (schurInverse A hA S t) (v (p (p z))))) = 0
  rw [hp, hr, map_neg, map_neg, sub_neg_eq_add]
  apply ext_basis hA.eigenvectorBasis
  intro j
  rw [inner_add_right, inner_spectralProjection, inner_spectralProjection, inner_zero_right]
  by_cases hj : hA.eigenvalues j ∈ S
  · have hvj := congrArg (inner ℂ (hA.eigenvectorBasis j)) hvp
    simp only [p, inner_spectralProjection, hj, ite_true, one_mul, inner_zero_right] at hvj
    have hrow := inner_perturbation_eigenfamily A V hA (fun _ : Unit => z) (fun _ => t)
      (fun _ => heig) j ()
    change _ + (if hA.eigenvalues j ∈ S then (1 : ℂ) else 0) *
      inner ℂ (hA.eigenvectorBasis j) (v (z - p z)) = 0
    rw [show v (z - p z) = v z - v (p z) by exact map_sub v z (p z), inner_sub_right]
    rw [show inner ℂ (hA.eigenvectorBasis j) (v (p z)) = 0 from hvj]
    dsimp [d, p, v]
    rw [inner_spectralMultiplier, inner_spectralProjection]
    simp only [hj, ite_true, one_mul, sub_zero]
    rw [hrow]
    push_cast
    ring
  · simp only [hj, ite_false, zero_mul, zero_add]

end Proof
