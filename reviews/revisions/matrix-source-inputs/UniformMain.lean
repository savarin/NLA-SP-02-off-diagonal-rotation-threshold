module

public import Proof.UniformNormalized
public import Proof.Rescale
import Mathlib.Tactic

set_option linter.style.header false

/-! The paper's uniform matrix theorem, with one constant before dimension and rescaling. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

set_option maxHeartbeats 800000 in
-- Finite spectral sums and the matrix/continuous-linear-map coercions need extra elaboration steps.
theorem uniform_normalized_bound (C : ℝ) (hC : 1 ≤ C)
    (hsepC : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
      (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
      ‖spectralProjection A hA I * spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l)
    (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    (S T : Finset ℝ) (hS : S.Nonempty) (hT : T.Nonempty)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 < 3 / 4) :
    ‖spectralProjection A hA (S : Set ℝ) - spectralProjection (A + V) (hA.add hV)
      (openNeighborhood (S : Set ℝ) (1 / 2))‖ ≤ uniformTheta C := by
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro s hs ht
    have hh := hsep s hs s ht
    norm_num at hh
  have hpart := spectralProjection_partition A hA S T hspec hdisj
  have hsep' : ∀ t ∈ T, ∀ s ∈ S, 1 ≤ |t - s| := by
    intro t ht s hs
    rw [abs_sub_comm]
    exact hsep s hs t ht
  let δ := localizationDelta (‖V‖ ^ 2)
  have hδ0 : 0 ≤ δ := localizationDelta_nonneg _ (sq_nonneg _)
  have hδ : δ < 1 / 2 := localizationDelta_lt_half _ (sq_nonneg _) hnorm
  have hloc := offDiagonal_spectral_localization A V hA hV S T hspec hsep h₀ h₁ δ hδ0
    (localizationDelta_equation _ (sq_nonneg _))
  have hQpart : spectralProjection (A + V) (hA.add hV) (openNeighborhood (T : Set ℝ) (1 / 2)) =
      1 - spectralProjection (A + V) (hA.add hV) (openNeighborhood (S : Set ℝ) (1 / 2)) := by
    rw [← spectralProjection_compl]
    apply spectralProjection_set_congr
    intro j
    change (hA.add hV).eigenvalues j ∈ openNeighborhood (T : Set ℝ) (1 / 2) ↔
      (hA.add hV).eigenvalues j ∉ openNeighborhood (S : Set ℝ) (1 / 2)
    by_cases hs : (hA.add hV).eigenvalues j ∈ openNeighborhood (S : Set ℝ) (1 / 2)
    · have ht : (hA.add hV).eigenvalues j ∉ openNeighborhood (T : Set ℝ) (1 / 2) :=
        fun ht => Set.disjoint_left.mp (half_neighborhoods_disjoint S T hsep) hs ht
      exact ⟨fun hh => False.elim (ht hh), fun hh => False.elim (hh hs)⟩
    · have ht : (hA.add hV).eigenvalues j ∈ openNeighborhood (T : Set ℝ) (1 / 2) := by
        rcases hloc j with ⟨s, hs', hjs⟩ | ⟨t, ht, hjt⟩
        · exact False.elim (hs ⟨s, hs', hjs.trans_lt hδ⟩)
        · exact ⟨t, ht, hjt.trans_lt hδ⟩
      exact ⟨fun _ => hs, fun _ => ht⟩
  have hdir0 := normalized_directed_uniform_bound C hC hsepC A V hA hV S T hS
    hspec hsep h₀ h₁ hnorm
  have hdir1 := normalized_directed_uniform_bound C hC hsepC A V hA hV T S hT
    (fun j => (hspec j).symm) hsep' (by simpa [hpart] using h₁)
    (by simpa [hpart] using h₀) hnorm
  rw [spectralProjection_compl] at hdir0 hdir1
  rw [hpart, hQpart] at hdir1
  simp only [sub_sub_cancel] at hdir1
  exact spectralProjection_gap_le_of_directed A (A + V) hA (hA.add hV) (S : Set ℝ)
    (openNeighborhood (S : Set ℝ) (1 / 2)) (uniformTheta C) (uniformTheta_bounds C hC).1
    hdir0 hdir1

/-- One universal constant works for every finite dimension and every positive gap. -/
theorem off_diagonal_threshold_uniform :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ∀ (n : ℕ) (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
        (hV : V.IsHermitian) (σ τ : Set ℝ), σ.Nonempty → τ.Nonempty →
        Set.range hA.eigenvalues = σ ∪ τ →
        ∀ (d : ℝ), 0 < d → (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) →
        spectralProjection A hA σ * V * spectralProjection A hA σ = 0 →
        (1 - spectralProjection A hA σ) * V * (1 - spectralProjection A hA σ) = 0 →
        ‖V‖ < (Real.sqrt 3 / 2) * d →
        ‖spectralProjection A hA σ -
          spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ ≤ θ := by
  obtain ⟨C, hC, hsepC⟩ := exists_spectral_separation_constant
  refine ⟨uniformTheta C, (uniformTheta_bounds C hC).1, (uniformTheta_bounds C hC).2, ?_⟩
  intro n A V hA hV σ τ hσ hτ hspec d hd hsep hoff₀ hoff₁ hV_lt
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
  have hSnonempty : S.Nonempty := by
    change (S : Set ℝ).Nonempty
    rw [hS]
    exact hσ.image _
  have hTnonempty : T.Nonempty := by
    change (T : Set ℝ).Nonempty
    rw [hT]
    exact hτ.image _
  have h := uniform_normalized_bound C hC (hsepC n) A' V' hA' hV' S T
    hSnonempty hTnonempty hspec' hsep' hoff₀' hoff₁' hnormsq
  rwa [hP, hQ] at h


end Proof
