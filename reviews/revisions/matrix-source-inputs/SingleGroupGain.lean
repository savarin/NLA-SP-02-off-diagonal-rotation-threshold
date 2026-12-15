module

public import Proof.SingleGroupMoment
import Mathlib.Tactic

set_option linter.style.header false

/-! Proposition (one): the quantitative exterior gain, following the paper's kernel pairing. -/

@[expose] public section

namespace Proof.GroupParameters

open Matrix
open scoped Classical

variable {I : Type*} [Fintype I] (g : GroupParameters) (u : I → ℝ)

/-- The paper's extra weight e(s), with r=s−c; the equivalent condition 6≤L² avoids a square root. -/
noncomputable def exteriorGain (r : ℝ) : ℝ :=
  if g.h + 2 ≤ |r| ∧ (6 ≤ g.L ^ 2 ∨ g.h + 3 ≤ |r|) then 1 / 225 else 0

theorem exteriorGain_nonneg (r : ℝ) : 0 ≤ g.exteriorGain r := by
  unfold exteriorGain
  split_ifs <;> norm_num

theorem tauKernel_pair_lower_gain (hu : ∀ i, |u i| < 1) (r : ℝ)
    (hr : |r| ≤ g.h ∨ g.h + 2 ≤ |r|) (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    (r ^ 2 - g.H ^ 2 + 2 * g.H * g.exteriorGain r) * kernelPair (fun _ _ => 1) G ≤
      kernelPair (g.tauKernel u r) G := by
  classical
  by_cases hextra : g.h + 2 ≤ |r| ∧ (6 ≤ g.L ^ 2 ∨ g.h + 3 ≤ |r|)
  · let T := g.tauKernel u r
    let O : Matrix I I ℝ := fun _ _ => 1
    let F : Matrix I I ℝ := fun i j => g.kernelF (u i) (u j)
    have heq : T - (r ^ 2 - g.H ^ 2) • O - (1 / 100 : ℝ) • F = (fun i j =>
        ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
          (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) -
            (1 / 100) * g.kernelF (u i) (u j) : Matrix I I ℝ) := by
      ext i j
      change _ - (r ^ 2 - g.H ^ 2) * 1 - (1 / 100) * g.kernelF (u i) (u j) = _
      dsimp [T, tauKernel]
      ring
    have hK : (T - (r ^ 2 - g.H ^ 2) • O - (1 / 100 : ℝ) • F).PosSemidef := by
      rw [heq]
      exact g.kernel_inequality_gain r hextra.1 hextra.2 u hu
    have hpair := kernelPair_nonneg _ G hK hG
    rw [kernelPair_sub_left, kernelPair_sub_left, kernelPair_smul_left,
      kernelPair_smul_left] at hpair
    have hF : (F - (1 / g.p) • O).PosSemidef := by
      convert (g.kernelF_posSemidef u hu).2 using 1
      ext i j
      change g.kernelF (u i) (u j) - (1 / g.p) * 1 = g.kernelF (u i) (u j) - 1 / g.p
      ring
    have hFpair := kernelPair_mono_left ((1 / g.p) • O) F G hF hG
    rw [kernelPair_smul_left] at hFpair
    have hO : 0 ≤ kernelPair O G :=
      kernelPair_nonneg O G (constant_kernel_posSemidef 1 zero_le_one) hG
    have hp := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) g.H_pos)).mp
      g.p_le_nine_eighths_div_H
    have hc : 2 * g.H / 225 ≤ (1 / 100 : ℝ) * (1 / g.p) := by
      rw [show (1 / 100 : ℝ) * (1 / g.p) = (1 / 100 : ℝ) / g.p by ring,
        le_div_iff₀ g.p_pos]
      nlinarith
    have hcoeff := mul_le_mul_of_nonneg_right hc hO
    have hscaled := mul_le_mul_of_nonneg_left hFpair (by norm_num : (0 : ℝ) ≤ 1 / 100)
    simp only [exteriorGain, hextra, ite_true]
    change (r ^ 2 - g.H ^ 2 + 2 * g.H * (1 / 225)) * kernelPair O G ≤ kernelPair T G
    nlinarith
  · simp only [exteriorGain, hextra, ite_false, mul_zero, add_zero]
    exact g.tauKernel_pair_lower u hu r hr G hG

theorem single_group_gram_bound_gain {S T : Type*} [Fintype S] [Fintype T]
    (hu : ∀ i, |u i| < 1) (r₀ : S → ℝ) (r₁ : T → ℝ)
    (G₀ : S → Matrix I I ℝ) (G₁ : T → Matrix I I ℝ)
    (hG₀ : ∀ s, (G₀ s).PosSemidef) (hG₁ : ∀ t, (G₁ t).PosSemidef)
    (hr₀ : ∀ s, g.H ≤ |r₀ s|) (hr₁ : ∀ t, |r₁ t| ≤ g.h ∨ g.h + 2 ≤ |r₁ t|)
    (h₀ : ((3 / 4 : ℝ) • (∑ t, G₁ t) - ∑ s, g.energyKernel u (r₀ s) ⊙ G₀ s).PosSemidef)
    (h₁ : ((3 / 4 : ℝ) • (∑ s, G₀ s) - ∑ t, g.energyKernel u (r₁ t) ⊙ G₁ t).PosSemidef)
    (hsigned : (∑ s, g.signedKernel u (r₀ s) ⊙ G₀ s) =
      ∑ t, g.signedKernel u (r₁ t) ⊙ G₁ t) :
    (∑ t, (r₁ t ^ 2 - g.H ^ 2 + 2 * g.H * g.exteriorGain (r₁ t)) *
      kernelPair (fun _ _ => 1) (G₁ t)) ≤ 0 := by
  have hbudget := g.single_group_tau_budget u hu r₀ r₁ G₀ G₁ hG₀ hG₁ hr₀ h₀ h₁ hsigned
  exact (Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) =>
    g.tauKernel_pair_lower_gain u hu (r₁ t) (hr₁ t) (G₁ t) (hG₁ t))).trans hbudget

end Proof.GroupParameters

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] {n : ℕ}

theorem single_group_spectral_moment_gain (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4) (g : GroupParameters) (c : ℝ)
    (hσ : ∀ j : OldIndex A hA S, g.H ≤ |c - hA.eigenvalues j|)
    (hcomp : ∀ j : OldIndex A hA Sᶜ,
      |c - hA.eigenvalues j| ≤ g.h ∨ g.h + 2 ≤ |c - hA.eigenvalues j|)
    (u : I → ℝ) (hu : ∀ i, |u i| < 1) (z : I → EuclideanSpace ℂ (Fin n))
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = ((c + g.a * u i : ℝ) : ℂ) • z i) :
    (∑ j : OldIndex A hA Sᶜ,
      ((c - hA.eigenvalues j) ^ 2 - g.H ^ 2 + 2 * g.H * g.exteriorGain (c - hA.eigenvalues j)) *
        ‖inner ℂ (hA.eigenvectorBasis j) (∑ i, z i)‖ ^ 2) ≤ 0 := by
  have hb := spectral_rows_two_bounds A V hA S h₀ h₁ hnorm g c u z heig
  have hs := spectral_rows_signed_identity A V hA hV S h₀ h₁ g c u z heig
  have h := g.single_group_gram_bound_gain u hu
    (fun j : OldIndex A hA S => c - hA.eigenvalues j)
    (fun j : OldIndex A hA Sᶜ => c - hA.eigenvalues j)
    (fun j => spectralRowGram A hA z j) (fun j => spectralRowGram A hA z j)
    (fun _ => realGram_posSemidef _) (fun _ => realGram_posSemidef _) hσ hcomp hb.1 hb.2 hs
  simpa only [spectralRowGram, kernelPair_one_realGram, inner_sum] using h

/-- Equation (single), including the extra 1/225 weight on the paper's exterior region. -/
theorem single_group_band_weight_gain (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4) (g : GroupParameters) (c : ℝ)
    (hσ : ∀ j : OldIndex A hA S, g.H ≤ |c - hA.eigenvalues j|)
    (hcomp : ∀ j : OldIndex A hA Sᶜ,
      |c - hA.eigenvalues j| ≤ g.h ∨ g.h + 2 ≤ |c - hA.eigenvalues j|)
    (z : EuclideanSpace ℂ (Fin n))
    (hz : toEuclideanLin (spectralProjection (A + V) (hA.add hV)
      {t | |t - c| < g.a}) z = z) :
    (∑ j : OldIndex A hA Sᶜ,
      (((c - hA.eigenvalues j) ^ 2 - g.H ^ 2) / (2 * g.H) +
        g.exteriorGain (c - hA.eigenvalues j)) * ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2) ≤ 0 := by
  obtain ⟨u, x, hu, heig, hsum⟩ := spectral_band_decomposition (A + V) (hA.add hV) g c z hz
  have h := single_group_spectral_moment_gain A V hA hV S h₀ h₁ hnorm g c hσ hcomp u hu x heig
  rw [hsum] at h
  have hdiv := div_nonpos_of_nonpos_of_nonneg h (by linarith [g.H_pos] : 0 ≤ 2 * g.H)
  rw [Finset.sum_div] at hdiv
  convert hdiv using 1
  apply Finset.sum_congr rfl
  intro j _
  field_simp [g.H_pos.ne'] <;> ring

end Proof
