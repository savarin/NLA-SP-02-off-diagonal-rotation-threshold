module

public import Proof.SpectralSigned
public import Proof.SpectralBand
import Mathlib.Tactic

set_option linter.style.header false

/-! The Section 4 moment bound for actual Hermitian matrices. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}

theorem kernelPair_one_realGram (z : I → E) :
    kernelPair (fun _ _ => 1) (realGram z) = ‖∑ i, z i‖ ^ 2 := by
  let := InnerProductSpace.complexToReal (G := E)
  exact kernelPair_one_gram z

/-- Section 4's one-group moment bound, derived from the matrix hypotheses. -/
theorem single_group_spectral_moment (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4) (g : GroupParameters) (c : ℝ)
    (hσ : ∀ j : OldIndex A hA S, g.H ≤ |c - hA.eigenvalues j|)
    (hcomp : ∀ j : OldIndex A hA Sᶜ,
      |c - hA.eigenvalues j| ≤ g.h ∨ g.h + 2 ≤ |c - hA.eigenvalues j|)
    (u : I → ℝ) (hu : ∀ i, |u i| < 1) (z : I → EuclideanSpace ℂ (Fin n))
    (heig : ∀ i, toEuclideanLin (A + V) (z i) = ((c + g.a * u i : ℝ) : ℂ) • z i) :
    (∑ j : OldIndex A hA Sᶜ, ((c - hA.eigenvalues j) ^ 2 - g.H ^ 2) *
      ‖inner ℂ (hA.eigenvectorBasis j) (∑ i, z i)‖ ^ 2) ≤ 0 := by
  have hb := spectral_rows_two_bounds A V hA S h₀ h₁ hnorm g c u z heig
  have hs := spectral_rows_signed_identity A V hA hV S h₀ h₁ g c u z heig
  have h := g.single_group_gram_bound u hu
    (fun j : OldIndex A hA S => c - hA.eigenvalues j)
    (fun j : OldIndex A hA Sᶜ => c - hA.eigenvalues j)
    (fun j => spectralRowGram A hA z j) (fun j => spectralRowGram A hA z j)
    (fun _ => realGram_posSemidef _) (fun _ => realGram_posSemidef _) hσ hcomp hb.1 hb.2 hs
  simpa only [spectralRowGram, kernelPair_one_realGram, inner_sum] using h

/-- A real spectral band can be parametrized by u∈(−1,1), even at zero components. -/
theorem single_group_band_moment (A V : Matrix (Fin n) (Fin n) ℂ)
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
    (∑ j : OldIndex A hA Sᶜ, ((c - hA.eigenvalues j) ^ 2 - g.H ^ 2) *
      ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2) ≤ 0 := by
  obtain ⟨u, x, hu, heig, hsum⟩ := spectral_band_decomposition (A + V) (hA.add hV) g c z hz
  have h := single_group_spectral_moment A V hA hV S h₀ h₁ hnorm g c hσ hcomp u hu x heig
  rwa [hsum] at h

end Proof
