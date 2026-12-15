module

public import Proof.GroupBands
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

set_option linter.style.header false

/-! Equation (distance): own-window masses and foreign-window costs, following the paper. -/

@[expose] public section

namespace Proof

open scoped Classical

theorem windowMass_bounds (l r s : ℝ) (hl : 1 ≤ s - l) (hr : 1 ≤ r - s) :
    (1 / 2 : ℝ) ≤ windowMass l r s ∧
      windowMass l r s ≤ s - l ∧ windowMass l r s ≤ r - s := by
  have hlen : 0 < r - l := by linarith
  have hprod := mul_nonneg (show 0 ≤ s - l - 1 by linarith) (show 0 ≤ r - s - 1 by linarith)
  unfold windowMass
  refine ⟨(le_div_iff₀ hlen).mpr ?_, (div_le_iff₀ hlen).mpr ?_, (div_le_iff₀ hlen).mpr ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (s - l)]
  · nlinarith [sq_nonneg (r - s)]

theorem windowWeight_ge_one (l r s : ℝ) (hlen : 0 < r - l)
    (hfar : s ≤ l - 1 ∨ r + 1 ≤ s) : 1 ≤ windowWeight l r s := by
  unfold windowWeight
  apply (le_div_iff₀ hlen).mpr
  rcases hfar with h | h
  · have hp := mul_nonneg (show 0 ≤ l - s - 1 by linarith) hlen.le
    nlinarith [sq_nonneg (l - s)]
  · have hp := mul_nonneg (show 0 ≤ s - r - 1 by linarith) hlen.le
    nlinarith [sq_nonneg (s - r)]

noncomputable def oldDistance (S : Finset ℝ) (s : ℝ) : ℝ := Metric.infDist s (S : Set ℝ)

theorem oldDistance_ge_one (S T : Finset ℝ) (hS : S.Nonempty)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (t : ℝ) (ht : t ∈ T) :
    1 ≤ oldDistance S t := by
  apply (Metric.le_infDist (show (S : Set ℝ).Nonempty from hS)).mpr
  intro s hs
  rw [Real.dist_eq, abs_sub_comm]
  exact hsep s hs t ht

/-- The nearest own-window endpoint is no farther than the old σ spectrum. -/
theorem own_endpoint_le_oldDistance (S T : Finset ℝ) (hS : S.Nonempty)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (g : SpectralGroup S T) (t : ℝ) (ht : t ∈ groupFiber S T g) :
    min (t - groupLeft S T g) (groupRight S T g - t) ≤ oldDistance S t := by
  apply (Metric.le_infDist (show (S : Set ℝ).Nonempty from hS)).mpr
  intro s hs
  rw [Real.dist_eq]
  have hb := groupFiber_bounds S T g t ht
  rcases sigma_outside_group S T hsep g s hs with h | h
  · have hsleft : s ≤ groupLeft S T g := h
    rw [abs_of_nonneg (by dsimp [groupLeft] at hsleft; linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have hsright : groupRight S T g ≤ s := h
    rw [abs_of_nonpos (by dsimp [groupRight] at hsright; linarith)]
    exact (min_le_right _ _).trans (by linarith)

theorem canonical_windowMass_bounds (S T : Finset ℝ) (hS : S.Nonempty)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (g : SpectralGroup S T) (t : ℝ) (ht : t ∈ groupFiber S T g) :
    (1 / 2 : ℝ) ≤ windowMass (groupLeft S T g) (groupRight S T g) t ∧
      windowMass (groupLeft S T g) (groupRight S T g) t ≤ oldDistance S t := by
  have hb := groupFiber_bounds S T g t ht
  have hm := windowMass_bounds (groupLeft S T g) (groupRight S T g) t
    (by dsimp [groupLeft]; linarith) (by dsimp [groupRight]; linarith)
  exact ⟨hm.1, (le_min hm.2.1 hm.2.2).trans (own_endpoint_le_oldDistance S T hS hsep g t ht)⟩

theorem canonical_foreign_weight_ge_one (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g : SpectralGroup S T)
    (t : ℝ) (ht : t ∈ T) (hforeign : gapSignature S t ≠ g.val) :
    1 ≤ windowWeight (groupLeft S T g) (groupRight S T g) t := by
  apply windowWeight_ge_one _ _ _ (sub_pos.mpr (group_window_length S T g))
  rcases tau_outside_group S T hsep g t ht hforeign with h | h
  · exact Or.inl (by dsimp [groupLeft]; linarith)
  · exact Or.inr (by dsimp [groupRight]; linarith)

end Proof
