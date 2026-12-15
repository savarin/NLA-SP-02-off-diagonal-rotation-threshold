module

public import Proof.Rescale
import Mathlib.Tactic

set_option linter.style.header false

/-! The finite catalog theorem at every positive gap. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The catalog's strict projection-gap assertion, after rescaling to gap one. -/
theorem off_diagonal_threshold (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (σ τ : Set ℝ)
    (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|)
    (hoff₀ : spectralProjection A hA σ * V * spectralProjection A hA σ = 0)
    (hoff₁ : (1 - spectralProjection A hA σ) * V * (1 - spectralProjection A hA σ) = 0)
    (hV_lt : ‖V‖ < (Real.sqrt 3 / 2) * d) :
    ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ < 1 := by
  classical
  have hfinσ : σ.Finite := (Set.finite_range hA.eigenvalues).subset (by
    intro x hx
    rw [hspec]
    exact Or.inl hx)
  have hfinτ : τ.Finite := (Set.finite_range hA.eigenvalues).subset (by
    intro x hx
    rw [hspec]
    exact Or.inr hx)
  have hfinS : (rescaleSet σ d).Finite := hfinσ.image (fun s => s / d)
  have hfinT : (rescaleSet τ d).Finite := hfinτ.image (fun s => s / d)
  let S := hfinS.toFinset
  let T := hfinT.toFinset
  have hS : (S : Set ℝ) = rescaleSet σ d := hfinS.coe_toFinset
  have hT : (T : Set ℝ) = rescaleSet τ d := hfinT.coe_toFinset
  let c : ℝ := 1 / d
  let A' := (c : ℂ) • A
  let V' := (c : ℂ) • V
  have hA' : A'.IsHermitian := real_smul_isHermitian A hA c
  have hV' : V'.IsHermitian := real_smul_isHermitian V hV c
  have hP : spectralProjection A' hA' (S : Set ℝ) = spectralProjection A hA σ := by
    rw [hS]
    exact spectralProjection_rescale A hA σ d hd hA'
  have hspec' : ∀ j, hA'.eigenvalues j ∈ S ∨ hA'.eigenvalues j ∈ T := by
    intro j
    obtain ⟨k, hk⟩ := eigenvalue_mem_range_of_basis A' hA' hA.eigenvectorBasis
      (fun k => c * hA.eigenvalues k) (toEuclideanLin_real_smul_eigen A hA c) j
    have hold : hA.eigenvalues k ∈ σ ∪ τ := by
      rw [← hspec]
      exact ⟨k, rfl⟩
    rcases hold with hkσ | hkτ
    · left
      change hA'.eigenvalues j ∈ (S : Set ℝ)
      rw [hS, hk]
      exact ⟨_, hkσ, by dsimp [c]; ring⟩
    · right
      change hA'.eigenvalues j ∈ (T : Set ℝ)
      rw [hT, hk]
      exact ⟨_, hkτ, by dsimp [c]; ring⟩
  have hsep' : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t| := by
    intro s hs t ht
    have hs' : s ∈ rescaleSet σ d := by rw [← hS]; exact hs
    have ht' : t ∈ rescaleSet τ d := by rw [← hT]; exact ht
    obtain ⟨s₀, hs₀, rfl⟩ := hs'
    obtain ⟨t₀, ht₀, rfl⟩ := ht'
    rw [← sub_div, abs_div, abs_of_pos hd, le_div_iff₀ hd]
    simpa only [one_mul] using hsep s₀ hs₀ t₀ ht₀
  have hoff₀' : spectralProjection A' hA' (S : Set ℝ) * V' *
      spectralProjection A' hA' (S : Set ℝ) = 0 := by
    rw [hP]
    dsimp [V']
    simp only [Matrix.mul_smul, Matrix.smul_mul, hoff₀, smul_zero]
  have hoff₁' : (1 - spectralProjection A' hA' (S : Set ℝ)) * V' *
      (1 - spectralProjection A' hA' (S : Set ℝ)) = 0 := by
    rw [hP]
    dsimp [V']
    simp only [Matrix.mul_smul, Matrix.smul_mul, hoff₁, smul_zero]
  have hc : 0 < c := one_div_pos.mpr hd
  have hnorm : ‖V'‖ < Real.sqrt 3 / 2 := by
    have hdiv : ‖V‖ / d < Real.sqrt 3 / 2 := (div_lt_iff₀ hd).mpr hV_lt
    dsimp [V']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    dsimp [c]
    simpa only [one_div, div_eq_mul_inv, mul_comm, mul_one] using hdiv
  have hnormsq : ‖V'‖ ^ 2 < 3 / 4 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have hn := Real.sqrt_nonneg (3 : ℝ)
    nlinarith [norm_nonneg V']
  have hQ : spectralProjection (A' + V') (hA'.add hV')
      (openNeighborhood (S : Set ℝ) (1 / 2)) =
      spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2)) := by
    have hsum : A' + V' = (c : ℂ) • (A + V) := by dsimp [A', V']; rw [smul_add]
    rw [hS]
    calc
      _ = spectralProjection ((c : ℂ) • (A + V))
          (real_smul_isHermitian (A + V) (hA.add hV) c)
          (openNeighborhood (rescaleSet σ d) (1 / 2)) :=
        spectralProjection_congr _ _ _ _ hsum _
      _ = _ := by
        rw [spectralProjection_real_smul, rescale_neighborhood_preimage σ d hd]
  have h := off_diagonal_threshold_normalized A' V' hA' hV' S T hspec' hsep'
    hoff₀' hoff₁' hnormsq
  rwa [hP, hQ] at h

end Proof
