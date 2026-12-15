module

public import Proof.SingleGroupMoment
public import Proof.GroupCancellation
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite group energies exclude an old-range/new-complement defect vector. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] {n : ℕ}

theorem windowWeight_centered (c H s : ℝ) (_hH : 0 < H) :
    windowWeight (c - H) (c + H) s = ((c - s) ^ 2 - H ^ 2) / (2 * H) := by
  unfold windowWeight
  have hd : c + H - (c - H) = 2 * H := by ring
  rw [hd]
  congr 1
  ring

/-- The full finite defect argument once the new spectral groups have been localized. -/
theorem localized_group_defect_zero (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4) (g : I → GroupParameters) (c : I → ℝ)
    (hσ : ∀ i s, s ∈ S → (g i).H ≤ |c i - s|)
    (hcomp : ∀ i (j : OldIndex A hA Sᶜ),
      |c i - hA.eigenvalues j| ≤ (g i).h ∨ (g i).h + 2 ≤ |c i - hA.eigenvalues j|)
    (hdisj : ∀ i k, i ≠ k → c i + (g i).H ≤ c k - (g k).H ∨
      c k + (g k).H ≤ c i - (g i).H)
    (hown : ∀ j : OldIndex A hA Sᶜ, ∃ i,
      c i - (g i).H < hA.eigenvalues j ∧ hA.eigenvalues j < c i + (g i).H)
    (z : I → EuclideanSpace ℂ (Fin n))
    (hband : ∀ i, toEuclideanLin (spectralProjection (A + V) (hA.add hV)
      {t | |t - c i| < (g i).a}) (z i) = z i)
    (hsum : toEuclideanLin (spectralProjection A hA S) (∑ i, z i) = ∑ i, z i) :
    (∀ i, z i = 0) ∧ (∑ i, z i) = 0 := by
  classical
  let l (i : I) := c i - (g i).H
  let r (i : I) := c i + (g i).H
  let own (j : OldIndex A hA Sᶜ) : I := (hown j).choose
  let ξ (i : I) (j : OldIndex A hA Sᶜ) := inner ℂ (hA.eigenvectorBasis j) (z i)
  have hlen (i : I) : l i < r i := by dsimp [l, r]; linarith [(g i).H_pos]
  have hs (j : OldIndex A hA Sᶜ) : (∑ i, ξ i j) = 0 := by
    rw [← inner_sum]
    exact spectralProjection_support A hA S _ hsum j j.property
  have henergy (i : I) : (∑ j : OldIndex A hA Sᶜ,
      windowWeight (l i) (r i) (hA.eigenvalues j) * ‖ξ i j‖ ^ 2) ≤ 0 := by
    have hm := single_group_band_moment A V hA hV S h₀ h₁ hnorm (g i) (c i)
      (fun j => hσ i _ j.property) (hcomp i) (z i) (hband i)
    dsimp [l, r, ξ]
    simp_rw [windowWeight_centered _ _ _ (g i).H_pos, div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    exact div_nonpos_of_nonpos_of_nonneg hm (by linarith [(g i).H_pos])
  have hzrow := window_cancellation_zero l r
    (fun j : OldIndex A hA Sᶜ => hA.eigenvalues j) own hlen hdisj
    (fun j => (hown j).choose_spec) ξ hs henergy
  have hp (i : I) : toEuclideanLin (spectralProjection A hA S) (z i) = z i := by
    apply ext_basis hA.eigenvectorBasis
    intro j
    rw [inner_spectralProjection]
    by_cases hj : hA.eigenvalues j ∈ S
    · simp [hj]
    · have hz : inner ℂ (hA.eigenvectorBasis j) (z i) = 0 := hzrow i ⟨j, hj⟩
      simp [hj, hz]
  have hz (i : I) : z i = 0 := by
    apply old_range_new_band_zero A V hA hV S {t | |t - c i| < (g i).a}
      (c i) (g i).a (g i).H (g i).a_pos.le (g i).H_pos.le
      (by linarith [(g i).H_sub_a_ge_half])
    · intro s hs
      rw [abs_sub_comm]
      exact hσ i s hs
    · intro t ht
      exact ht.le
    · exact h₀
    · exact hp i
    · exact hband i
  exact ⟨hz, by simp [hz]⟩

end Proof
