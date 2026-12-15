module

public import Proof.DirectionalSchur
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite nearest-point certificates for the directional product test. -/

@[expose] public section

namespace Proof

/-- A finite strict product condition has simultaneous positive lower-distance witnesses. -/
theorem positive_product_certificate (X Y : Finset ℝ) (w : ℝ)
    (hx : ∀ x ∈ X, 0 < x) (hy : ∀ y ∈ Y, 0 < y)
    (hxy : ∀ x ∈ X, ∀ y ∈ Y, w < x * y) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (∀ x ∈ X, a ≤ x) ∧ (∀ y ∈ Y, b ≤ y) ∧ w < a * b := by
  classical
  by_cases hX : X.Nonempty
  · let a := X.min' hX
    have ha : 0 < a := hx _ (Finset.min'_mem _ _)
    have haX : ∀ x ∈ X, a ≤ x := fun x hx => Finset.min'_le _ _ hx
    by_cases hY : Y.Nonempty
    · let b := Y.min' hY
      exact ⟨a, b, ha, hy _ (Finset.min'_mem _ _), haX,
        (fun y hy => Finset.min'_le _ _ hy),
        hxy _ (Finset.min'_mem _ _) _ (Finset.min'_mem _ _)⟩
    · have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
      refine ⟨a, (|w| + 1) / a, ha, div_pos (by positivity) ha, haX, ?_, ?_⟩
      · simp [hY0]
      · rw [mul_div_cancel₀ _ ha.ne']
        linarith [le_abs_self w]
  · have hX0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    by_cases hY : Y.Nonempty
    · let b := Y.min' hY
      have hb : 0 < b := hy _ (Finset.min'_mem _ _)
      refine ⟨(|w| + 1) / b, b, div_pos (by positivity) hb, hb, ?_,
        (fun y hy => Finset.min'_le _ _ hy), ?_⟩
      · simp [hX0]
      · rw [div_mul_cancel₀ _ hb.ne']
        linarith [le_abs_self w]
    · have hY0 : Y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY
      refine ⟨|w| + 1, 1, by positivity, by norm_num, ?_, ?_, ?_⟩
      · simp [hX0]
      · simp [hY0]
      · simp only [mul_one]
        linarith [le_abs_self w]

end Proof
