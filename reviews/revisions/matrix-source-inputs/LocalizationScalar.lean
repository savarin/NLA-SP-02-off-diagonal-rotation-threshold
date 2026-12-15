module

public import Proof.GroupBands
public import Proof.SpectralLocalization
import Mathlib.Tactic

set_option linter.style.header false

/-! Scalar strip products and the quadratic localization radius in Section 2. -/

@[expose] public section

namespace Proof

/-- The right strip between the canonical band and the open half-neighborhood has no spectrum. -/
theorem right_strip_product (g : GroupParameters) (r s t : ℝ)
    (ha : g.a ≤ r) (hr : r < g.h + 1 / 2) (hs : g.H ≤ |s|)
    (ht : |t| ≤ g.h ∨ g.h + 2 ≤ |t|)
    (hside : (r < s ∧ r < t) ∨ (s < r ∧ t < r)) : 3 / 4 ≤ (s - r) * (t - r) := by
  have har : g.h < r := by have hb := g.b_pos; dsimp [GroupParameters.a] at ha; linarith
  have hr0 : 0 < r := lt_of_le_of_lt g.h_nonneg har
  have hH : g.H = g.h + 1 := rfl
  rcases hside with ⟨hrs, hrt⟩ | ⟨hsr, htr⟩
  · have hs' : g.H ≤ s := by
      rcases le_abs.mp hs with h | h
      · exact h
      · linarith
    have ht' : g.h + 2 ≤ t := by
      rcases ht with h | h
      · have hb := (abs_le.mp h).2
        linarith
      · rcases le_abs.mp h with h | h
        · exact h
        · linarith [g.h_nonneg]
    have hp := mul_nonneg (show 0 ≤ s - g.H by linarith) (show 0 ≤ t - r by linarith)
    have hq := mul_nonneg (show 0 ≤ g.H - r by linarith) (show 0 ≤ t - (g.h + 2) by linarith)
    have he := mul_pos (show 0 < g.H - r - 1 / 2 by linarith)
      (show 0 < g.h + 2 - r by linarith)
    nlinarith
  · have hs' : s ≤ -g.H := by
      rcases le_abs.mp hs with h | h
      · linarith
      · linarith
    have ht' : t ≤ g.h := by
      rcases ht with h | h
      · exact (abs_le.mp h).2
      · rcases le_abs.mp h with h | h
        · linarith
        · linarith [g.h_nonneg]
    have hid : (g.a + g.H) * (g.a - g.h) = 3 / 4 := by
      dsimp [GroupParameters.a, GroupParameters.H]
      nlinarith [g.relation]
    have hm := mul_nonneg (show 0 ≤ r - g.a by linarith)
      (show 0 ≤ r + g.a + g.H - g.h by linarith [g.a_pos])
    have hp := mul_nonneg (show 0 ≤ -g.H - s by linarith) (show 0 ≤ r - t by linarith)
    have hq := mul_nonneg (show 0 ≤ r + g.H by linarith) (show 0 ≤ g.h - t by linarith)
    nlinarith

/-- Reflection gives the same product bound in either strip. -/
theorem strip_same_side_product (g : GroupParameters) (r s t : ℝ)
    (ha : g.a ≤ |r|) (hr : |r| < g.h + 1 / 2) (hs : g.H ≤ |s|)
    (ht : |t| ≤ g.h ∨ g.h + 2 ≤ |t|)
    (hside : (r < s ∧ r < t) ∨ (s < r ∧ t < r)) : 3 / 4 ≤ (s - r) * (t - r) := by
  by_cases hr0 : 0 ≤ r
  · exact right_strip_product g r s t (by simpa [abs_of_nonneg hr0] using ha)
      (by simpa [abs_of_nonneg hr0] using hr) hs ht hside
  · have hside' : (-r < -s ∧ -r < -t) ∨ (-s < -r ∧ -t < -r) := by
      rcases hside with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    have h := right_strip_product g (-r) (-s) (-t)
      (by simpa [abs_of_neg (lt_of_not_ge hr0)] using ha)
      (by simpa [abs_of_neg (lt_of_not_ge hr0)] using hr)
      (by simpa only [abs_neg] using hs) (by simpa only [abs_neg] using ht) hside'
    convert h using 1 <;> ring

noncomputable def localizationDelta (w : ℝ) : ℝ := (Real.sqrt (1 + 4 * w) - 1) / 2

theorem localizationDelta_nonneg (w : ℝ) (hw : 0 ≤ w) : 0 ≤ localizationDelta w := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + 4 * w by linarith)
  have hs := Real.sqrt_nonneg (1 + 4 * w)
  dsimp [localizationDelta]
  nlinarith

theorem localizationDelta_equation (w : ℝ) (hw : 0 ≤ w) :
    localizationDelta w * (1 + localizationDelta w) = w := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + 4 * w by linarith)
  dsimp [localizationDelta]
  nlinarith

theorem localizationDelta_lt_half (w : ℝ) (hw : 0 ≤ w) (hw' : w < 3 / 4) :
    localizationDelta w < 1 / 2 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + 4 * w by linarith)
  have hs := Real.sqrt_nonneg (1 + 4 * w)
  dsimp [localizationDelta]
  nlinarith

end Proof
