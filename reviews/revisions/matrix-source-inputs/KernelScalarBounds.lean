module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.GroupParameters
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Scalar endpoint bounds in the hard exterior range, Section 3

These are exact polynomial bounds, with no numerical mesh or external certificate.
They are the arithmetic part of the multiplier argument, not the operator multiplier estimate.
-/

@[expose] public section

namespace Proof

/-- First endpoint polynomial divided by L^5, with x = 1/L. -/
theorem first_endpoint_normalized (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ 5 / 12)
    (hx₂ : x ^ 2 ≤ 1 / 6) :
    200 < 4750 + 1925 * x - 24040 * x ^ 2 - 18965 * x ^ 3 +
      14154 * x ^ 4 - 936 * x ^ 5 := by
  have hx₃ : x ^ 3 ≤ x / 6 := by
    have h := mul_le_mul_of_nonneg_left hx₂ hx₀
    nlinarith
  have htail : 0 ≤ 14154 * x ^ 4 - 936 * x ^ 5 := by
    have h := mul_nonneg (pow_nonneg hx₀ 4) (show 0 ≤ 14154 - 936 * x by linarith)
    nlinarith
  nlinarith

/-- Second endpoint polynomial divided by L^5, with the source's exact reciprocal bounds. -/
theorem second_endpoint_normalized (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ≤ 5 / 12)
    (hx₂ : x ^ 2 ≤ 1 / 6) :
    200 < 2500 - 2025 * x - 2815 * x ^ 2 - 4335 * x ^ 3 -
      18543 * x ^ 4 + 342 * x ^ 5 := by
  have hx₃ : x ^ 3 ≤ 5 / 72 := by
    have h := mul_le_mul hx hx₂ (sq_nonneg x) (by norm_num : (0 : ℝ) ≤ 5 / 12)
    nlinarith
  have hx₄ : x ^ 4 ≤ 1 / 36 := by
    have h := mul_self_le_mul_self (sq_nonneg x) hx₂
    nlinarith
  nlinarith [pow_nonneg hx₀ 5]

/-- The two reciprocal bounds used in the manuscript are exact consequences of L² ≥ 6. -/
theorem hard_range_reciprocal_bounds (L : ℝ) (hL : 0 < L) (hL₂ : 6 ≤ L ^ 2) :
    0 ≤ 1 / L ∧ 1 / L ≤ 5 / 12 ∧ (1 / L) ^ 2 ≤ 1 / 6 := by
  have hLmin : 12 / 5 < L := by nlinarith
  refine ⟨(one_div_pos.mpr hL).le, ?_, ?_⟩
  · rw [div_le_iff₀ hL]
    linarith
  · have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 6) hL₂
    simpa only [div_pow, one_pow] using h

/-- The first polynomial in the two displayed endpoint expansions exceeds 200L^5. -/
theorem first_endpoint_polynomial (L : ℝ) (hL : 0 < L) (hL₂ : 6 ≤ L ^ 2) :
    200 * L ^ 5 < 4750 * L ^ 5 + 1925 * L ^ 4 - 24040 * L ^ 3 -
      18965 * L ^ 2 + 14154 * L - 936 := by
  obtain ⟨hx₀, hx, hx₂⟩ := hard_range_reciprocal_bounds L hL hL₂
  have h := mul_lt_mul_of_pos_right (first_endpoint_normalized (1 / L) hx₀ hx hx₂) (pow_pos hL 5)
  have heq : (4750 + 1925 * (1 / L) - 24040 * (1 / L) ^ 2 -
      18965 * (1 / L) ^ 3 + 14154 * (1 / L) ^ 4 - 936 * (1 / L) ^ 5) * L ^ 5 =
      4750 * L ^ 5 + 1925 * L ^ 4 - 24040 * L ^ 3 - 18965 * L ^ 2 + 14154 * L - 936 := by
    field_simp [hL.ne']
  rw [heq] at h
  exact h

/-- The second polynomial in the two displayed endpoint expansions exceeds 200L^5. -/
theorem second_endpoint_polynomial (L : ℝ) (hL : 0 < L) (hL₂ : 6 ≤ L ^ 2) :
    200 * L ^ 5 < 2500 * L ^ 5 - 2025 * L ^ 4 - 2815 * L ^ 3 -
      4335 * L ^ 2 - 18543 * L + 342 := by
  obtain ⟨hx₀, hx, hx₂⟩ := hard_range_reciprocal_bounds L hL hL₂
  have h := mul_lt_mul_of_pos_right (second_endpoint_normalized (1 / L) hx₀ hx hx₂) (pow_pos hL 5)
  have heq : (2500 - 2025 * (1 / L) - 2815 * (1 / L) ^ 2 -
      4335 * (1 / L) ^ 3 - 18543 * (1 / L) ^ 4 + 342 * (1 / L) ^ 5) * L ^ 5 =
      2500 * L ^ 5 - 2025 * L ^ 4 - 2815 * L ^ 3 - 4335 * L ^ 2 - 18543 * L + 342 := by
    field_simp [hL.ne']
  rw [heq] at h
  exact h

/-- A concave quadratic lies above the smaller of its endpoint bounds. -/
theorem quadratic_ge_of_endpoints (A B C l r x k : ℝ) (hA : A ≤ 0)
    (hl : l ≤ x) (hr : x ≤ r)
    (hleft : k ≤ A * l ^ 2 + B * l + C) (hright : k ≤ A * r ^ 2 + B * r + C) :
    k ≤ A * x ^ 2 + B * x + C := by
  rcases eq_or_lt_of_le (hl.trans hr) with heq | hlt
  · have hx : x = l := by linarith
    simpa [hx] using hleft
  · have h₀ := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hleft)
    have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hright)
    have h₂ := mul_nonneg
      (mul_nonneg (neg_nonneg.mpr hA) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)))
      (sub_nonneg.mpr hlt.le)
    have heq : (r - l) * (A * x ^ 2 + B * x + C - k) =
        (r - x) * (A * l ^ 2 + B * l + C - k) +
        (x - l) * (A * r ^ 2 + B * r + C - k) +
        (-A) * ((x - l) * (r - x)) * (r - l) := by ring
    have hnonneg : 0 ≤ (r - l) * (A * x ^ 2 + B * x + C - k) := by
      rw [heq]
      linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (sub_pos.mpr hlt))

noncomputable def hardJ (L : ℝ) : ℝ := 3 / 2 - 1 / (5 * L)

/-- The explicit concave quadratic D₀ from the hard exterior scalar bound. -/
noncomputable def hardD0 (L m : ℝ) : ℝ :=
  16 * (m - L - 3 / 4) - 3 * hardJ L * (hardJ L * m - (L - 1) / 2) *
    (1 + (m - 3 * L / 2 + 1 / 2) / (L ^ 2 + 7 / 5))

theorem hardD0_first_expansion (L : ℝ) (hL : 0 < L) :
    1000 * L ^ 2 * (L ^ 2 + 7 / 5) * hardD0 L (2 * L + 2) =
      4750 * L ^ 5 + 1925 * L ^ 4 - 24040 * L ^ 3 -
        18965 * L ^ 2 + 14154 * L - 936 := by
  unfold hardD0 hardJ
  field_simp
  ring

theorem hardD0_second_expansion (L : ℝ) (hL : 0 < L) :
    1000 * L * (L ^ 2 + 7 / 5) * hardD0 L (L ^ 2 + L) =
      2500 * L ^ 5 - 2025 * L ^ 4 - 2815 * L ^ 3 -
        4335 * L ^ 2 - 18543 * L + 342 := by
  unfold hardD0 hardJ
  field_simp
  ring

theorem hardD0_first_lower (L : ℝ) (hL : 0 < L) (hL₂ : 6 ≤ L ^ 2) :
    4 * L / 25 ≤ hardD0 L (2 * L + 2) := by
  have hden : 0 < 1000 * L ^ 2 * (L ^ 2 + 7 / 5) := by positivity
  have hcap : (1000 * L ^ 2 * (L ^ 2 + 7 / 5)) * (4 * L / 25) ≤ 200 * L ^ 5 := by
    have h := mul_nonneg (pow_nonneg hL.le 3) (show 0 ≤ L ^ 2 - 28 / 5 by linarith)
    nlinarith
  have hstrict : (1000 * L ^ 2 * (L ^ 2 + 7 / 5)) * (4 * L / 25) <
      (1000 * L ^ 2 * (L ^ 2 + 7 / 5)) * hardD0 L (2 * L + 2) := by
    rw [hardD0_first_expansion L hL]
    exact hcap.trans_lt (first_endpoint_polynomial L hL hL₂)
  exact ((mul_lt_mul_iff_right₀ hden).mp hstrict).le

theorem hardD0_second_lower (L : ℝ) (hL : 0 < L) (hL₂ : 6 ≤ L ^ 2) :
    4 * L / 25 ≤ hardD0 L (L ^ 2 + L) := by
  have hden : 0 < 1000 * L * (L ^ 2 + 7 / 5) := by positivity
  have hL₁ : 1 ≤ L := by nlinarith
  have hcap : (1000 * L * (L ^ 2 + 7 / 5)) * (4 * L / 25) ≤ 200 * L ^ 5 := by
    have h₀ := mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 28 / 5 by linarith)
    have h₁ := mul_nonneg (pow_nonneg hL.le 4) (sub_nonneg.mpr hL₁)
    nlinarith
  have hstrict : (1000 * L * (L ^ 2 + 7 / 5)) * (4 * L / 25) <
      (1000 * L * (L ^ 2 + 7 / 5)) * hardD0 L (L ^ 2 + L) := by
    rw [hardD0_second_expansion L hL]
    exact hcap.trans_lt (second_endpoint_polynomial L hL hL₂)
  exact ((mul_lt_mul_iff_right₀ hden).mp hstrict).le

/-- The scalar lower bound on D₀ throughout the full closed hard interval. -/
theorem hardD0_lower (L m : ℝ) (hL : 0 < L) (hL₂ : 6 ≤ L ^ 2)
    (hm₀ : 2 * L + 2 ≤ m) (hm₁ : m ≤ L ^ 2 + L) :
    4 * L / 25 ≤ hardD0 L m := by
  let J := hardJ L
  let D := L ^ 2 + 7 / 5
  let R := D - 3 * L / 2 + 1 / 2
  let h := (L - 1) / 2
  let A := -3 * J ^ 2 / D
  let B := 16 - 3 * J * (J * R - h) / D
  let C := -16 * L - 12 + 3 * J * h * R / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : A ≤ 0 := by
    dsimp [A]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg J]) hD.le
  have hquad (x : ℝ) : hardD0 L x = A * x ^ 2 + B * x + C := by
    dsimp [hardD0, A, B, C, J, R, D, h]
    field_simp
    ring
  rw [hquad]
  apply quadratic_ge_of_endpoints A B C (2 * L + 2) (L ^ 2 + L) m (4 * L / 25)
    hA hm₀ hm₁
  · rw [← hquad]
    exact hardD0_first_lower L hL hL₂
  · rw [← hquad]
    exact hardD0_second_lower L hL hL₂

end Proof
