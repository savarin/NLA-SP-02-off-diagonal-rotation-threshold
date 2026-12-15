module

public import Proof.UniformTails
public import Proof.TailMoments
import Mathlib.Tactic

set_option linter.style.header false

/-! The spectral-row connection needed to instantiate the Section 6 moment bounds. -/

@[expose] public section

namespace Proof

open Matrix MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

theorem oldDistance_mem_farFrom (S : Finset ℝ) (hS : S.Nonempty) (x t : ℝ) :
    t ≤ oldDistance S x ↔ x ∈ farFrom (S : Set ℝ) t := by
  rw [oldDistance, Metric.le_infDist (by simpa using hS)]
  simp only [farFrom, Set.mem_setOf_eq, Real.dist_eq]

/-- Parseval identifies the scalar tail distribution with the old spectral far cutoff. -/
theorem old_row_tail_mass (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Finset ℝ) (hS : S.Nonempty) (z : EuclideanSpace ℂ (Fin n)) (t : ℝ) (ht : 0 < t) :
    tailMass (fun j : ComplementIndex A hA S => oldDistance S (hA.eigenvalues j))
      (fun j => ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2) t =
      ‖toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t)) z‖ ^ 2 := by
  unfold tailMass
  rw [← Finset.sum_subtype (Finset.univ.filter (fun j => hA.eigenvalues j ∉ S))
    (by simp) (fun j => if t ≤ oldDistance S (hA.eigenvalues j) then
      ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2 else 0), Finset.sum_filter]
  rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_spectralProjection]
  by_cases hj : hA.eigenvalues j ∈ S
  · have hnot : hA.eigenvalues j ∉ farFrom (S : Set ℝ) t := by
      intro hh
      have hbad := hh _ hj
      simp only [sub_self, abs_zero] at hbad
      linarith
    simp [hj, hnot]
  · by_cases hd : t ≤ oldDistance S (hA.eigenvalues j)
    · have hfar := (oldDistance_mem_farFrom S hS _ _).mp hd
      simp [hj, hd, hfar]
    · have hfar : hA.eigenvalues j ∉ farFrom (S : Set ℝ) t := fun hh =>
        hd ((oldDistance_mem_farFrom S hS _ _).mpr hh)
      simp [hj, hd, hfar]

/-- The own-group row tail is dominated by the Hilbert direct sum of all group cutoffs. -/
theorem own_row_tail_mass_le {I : Type*} [Fintype I]
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Finset ℝ) (hS : S.Nonempty) (own : ComplementIndex A hA S → I)
    (x : I → EuclideanSpace ℂ (Fin n)) (t : ℝ) (ht : 0 < t) :
    tailMass (fun j : ComplementIndex A hA S => oldDistance S (hA.eigenvalues j))
      (fun j => ‖inner ℂ (hA.eigenvectorBasis j) (x (own j))‖ ^ 2) t ≤
      familyNorm (fun i => toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t))
        (x i)) ^ 2 := by
  rw [familyNorm_sq]
  simp_rw [← old_row_tail_mass A hA S hS _ t ht]
  unfold tailMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  by_cases hd : t ≤ oldDistance S (hA.eigenvalues j)
  · simp only [hd, ite_true]
    exact Finset.single_le_sum (f := fun i : I =>
      ‖inner ℂ (hA.eigenvectorBasis j) (x i)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (own j))
  · simp [hd]

/-- A vector's checked squared tail gives exactly the first Y-moment constant. -/
theorem old_row_first_moment (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Finset ℝ) (hS : S.Nonempty) (z : EuclideanSpace ℂ (Fin n))
    (τ : ComplementIndex A hA S → ℝ)
    (hd : ∀ j : ComplementIndex A hA S, 1 ≤ oldDistance S (hA.eigenvalues j))
    (hτ : ∀ j, τ j ≤ oldDistance S (hA.eigenvalues j)) (C mass : ℝ)
    (hmass : ‖z - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) z‖ ^ 2 ≤ mass)
    (htail : ∀ t : ℝ, 1 ≤ t →
      ‖toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t)) z‖ ^ 2 ≤ C / t ^ 2) :
    (∑ j, τ j * ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2) ≤ mass + C := by
  apply first_moment_from_tail _ _ τ (fun _ => sq_nonneg _) hd hτ C mass
  · simpa only [old_complement_coeff_norm] using hmass
  · intro t ht
    rw [old_row_tail_mass A hA S hS z t (by linarith)]
    exact htail t ht

theorem own_row_total_mass_le {I : Type*} [Fintype I]
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Finset ℝ) (own : ComplementIndex A hA S → I)
    (x : I → EuclideanSpace ℂ (Fin n)) :
    (∑ j : ComplementIndex A hA S, ‖inner ℂ (hA.eigenvectorBasis j) (x (own j))‖ ^ 2) ≤
      ∑ i, ‖x i‖ ^ 2 := by
  calc
    _ ≤ ∑ j : ComplementIndex A hA S, ∑ i, ‖inner ℂ (hA.eigenvectorBasis j) (x i)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => Finset.single_le_sum
        (f := fun i : I => ‖inner ℂ (hA.eigenvectorBasis j) (x i)‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ (own j))
    _ = ∑ i, ‖x i - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) (x i)‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [old_complement_coeff_norm]
    _ ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      have hh := spectralProjection_pythagoras A hA (S : Set ℝ) (x i)
      nlinarith [sq_nonneg ‖toEuclideanLin (spectralProjection A hA (S : Set ℝ)) (x i)‖]

/-- All three constants in (moments), for the actual spectral rows, from the checked tail bounds. -/
theorem spectral_moments_from_tails {I : Type*} [Fintype I]
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Finset ℝ) (hS : S.Nonempty) (own : ComplementIndex A hA S → I)
    (x : I → EuclideanSpace ℂ (Fin n)) (y : EuclideanSpace ℂ (Fin n))
    (τ : ComplementIndex A hA S → ℝ)
    (hd : ∀ j : ComplementIndex A hA S, 1 ≤ oldDistance S (hA.eigenvalues j))
    (hτ : ∀ j, τ j ≤ oldDistance S (hA.eigenvalues j)) (C ρ : ℝ)
    (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hunit : (∑ i, ‖x i‖ ^ 2) ≤ 1)
    (hmass : ‖y - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) y‖ ^ 2 ≤ ρ ^ 2)
    (hytail : ∀ t : ℝ, 1 ≤ t →
      ‖toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t)) y‖ ≤ 4 * C * ρ / t)
    (hxtail : ∀ t : ℝ, 1 ≤ t →
      familyNorm (fun i => toEuclideanLin (spectralProjection A hA (farFrom (S : Set ℝ) t))
        (x i)) ≤ 6 * C / t) :
    (∑ j, τ j * ‖inner ℂ (hA.eigenvectorBasis j) y‖ ^ 2) ≤ (1 + 16 * C ^ 2) * ρ ^ 2 ∧
    (∑ j, τ j * ‖inner ℂ (hA.eigenvectorBasis j) (x (own j))‖ ^ 2) ≤ 1 + 36 * C ^ 2 ∧
    ∀ M : ℝ, 1 ≤ M →
      (∑ j ∈ Finset.univ.filter (fun j : ComplementIndex A hA S => M < oldDistance S (hA.eigenvalues j)),
        τ j * ‖inner ℂ (hA.eigenvectorBasis j) (x (own j))‖ ^ 2) ≤ 72 * C ^ 2 / M := by
  let d := fun j : ComplementIndex A hA S => oldDistance S (hA.eigenvalues j)
  let m := fun j : ComplementIndex A hA S => ‖inner ℂ (hA.eigenvectorBasis j) (x (own j))‖ ^ 2
  have htail : ∀ t : ℝ, 1 ≤ t → tailMass d m t ≤ (36 * C ^ 2) / t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hb := own_row_tail_mass_le A hA S hS own x t ht0
    have hh := pow_le_pow_left₀ (familyNorm_nonneg _) (hxtail t ht) 2
    apply hb.trans
    convert hh using 1 <;> ring
  have hY := old_row_first_moment A hA S hS y τ hd hτ (16 * C ^ 2 * ρ ^ 2) (ρ ^ 2)
    hmass (by
      intro t ht
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hytail t ht) 2
      convert hh using 1 <;> ring)
  have hZ := first_moment_from_tail d m τ (fun _ => sq_nonneg _) hd hτ (36 * C ^ 2) 1
    ((own_row_total_mass_le A hA S own x).trans hunit) htail
  refine ⟨?_, hZ, ?_⟩
  · convert hY using 1 <;> ring
  · intro M hM
    have hh := restricted_moment_from_tail d m τ (fun _ => sq_nonneg _) hτ (36 * C ^ 2)
      M hM htail
    convert hh using 1 <;> ring

end Proof
