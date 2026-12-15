module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

set_option linter.style.header false

/-! The finite layer-cake argument converting squared tails into first moments in Section 6. -/

@[expose] public section

namespace Proof

open MeasureTheory Set

open scoped Classical

variable {I : Type*} [Fintype I]

noncomputable def tailMass (d m : I → ℝ) (t : ℝ) := ∑ i, if t ≤ d i then m i else 0

theorem tail_term_indicator (d m M : ℝ) :
    (Ioi M).indicator (fun t : ℝ => if t ≤ d then m else 0) =
      (Ioc M d).indicator (fun _ : ℝ => m) := by
  funext t
  by_cases hM : M < t <;> by_cases hd : t ≤ d <;> simp [hM, hd]

theorem tail_term_integrable (d m M : ℝ) :
    IntegrableOn (fun t : ℝ => if t ≤ d then m else 0) (Ioi M) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mp
  rw [tail_term_indicator]
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  apply integrableOn_const <;> simp

theorem tail_term_integral (d m M : ℝ) :
    (∫ t : ℝ in Ioi M, if t ≤ d then m else 0) = max (d - M) 0 * m := by
  rw [← integral_indicator measurableSet_Ioi, tail_term_indicator,
    integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
  rfl

theorem tailMass_integrable (d m : I → ℝ) (M : ℝ) : IntegrableOn (tailMass d m) (Ioi M) := by
  exact integrable_finsetSum _ fun i _ => tail_term_integrable (d i) (m i) M

theorem tailMass_integral (d m : I → ℝ) (M : ℝ) :
    (∫ t : ℝ in Ioi M, tailMass d m t) = ∑ i, max (d i - M) 0 * m i := by
  simp only [tailMass]
  rw [integral_finsetSum _ (fun i _ => tail_term_integrable (d i) (m i) M)]
  simp_rw [tail_term_integral]

/-- Integrating a C/t² tail costs at most C/M. -/
theorem tailMass_integral_bound (d m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (C M : ℝ)
    (hM : 1 ≤ M) (htail : ∀ t : ℝ, 1 ≤ t → tailMass d m t ≤ C / t ^ 2) :
    (∫ t : ℝ in Ioi M, tailMass d m t) ≤ C / M := by
  have hM0 : 0 < M := by linarith
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (-2 : ℝ)) (Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0).const_mul C
  have hb := integral_mono_ae (tailMass_integrable d m M) hi (by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    change M < t at ht
    have ht0 : 0 < t := lt_trans hM0 ht
    have hh := htail t (by linarith : 1 ≤ t)
    have he : C / t ^ 2 = C * t ^ (-2 : ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
      ring
    simpa only [he] using hh)
  have he : (∫ t : ℝ in Ioi M, C * t ^ (-2 : ℝ)) = C / M := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hM0]
    norm_num [Real.rpow_neg_one]
    ring
  rwa [he] at hb

/-- The full first moment is bounded by total mass plus the integrated tail. -/
theorem first_moment_from_tail (d m τ : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hd : ∀ i, 1 ≤ d i) (hτ : ∀ i, τ i ≤ d i) (C mass : ℝ)
    (hmass : (∑ i, m i) ≤ mass)
    (htail : ∀ t : ℝ, 1 ≤ t → tailMass d m t ≤ C / t ^ 2) :
    (∑ i, τ i * m i) ≤ mass + C := by
  have hb := tailMass_integral_bound d m hm C 1 (by norm_num) htail
  rw [tailMass_integral] at hb
  simp only [div_one] at hb
  have he : (∑ i, d i * m i) = (∑ i, m i) + ∑ i, max (d i - 1) 0 * m i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [max_eq_left (by linarith [hd i])]
    ring
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_right (hτ i) (hm i))
  linarith

/-- Above M, the extra M times tail mass doubles the C/M estimate. -/
theorem restricted_moment_from_tail (d m τ : I → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hτ : ∀ i, τ i ≤ d i) (C M : ℝ) (hM : 1 ≤ M)
    (htail : ∀ t : ℝ, 1 ≤ t → tailMass d m t ≤ C / t ^ 2) :
    (∑ i ∈ Finset.univ.filter (fun i => M < d i), τ i * m i) ≤ 2 * C / M := by
  have hM0 : 0 < M := by linarith
  have hb := tailMass_integral_bound d m hm C M hM htail
  have ht := htail M hM
  have he : (∑ i, if M < d i then d i * m i else 0) ≤
      M * tailMass d m M + ∫ t : ℝ in Ioi M, tailMass d m t := by
    rw [tailMass_integral, tailMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : M < d i
    · simp only [h, ite_true, h.le, max_eq_left (sub_nonneg.mpr h.le)]
      ring_nf
      exact le_rfl
    · simp only [h, ite_false]
      have hmi := hm i
      positivity
  have hle : (∑ i ∈ Finset.univ.filter (fun i => M < d i), τ i * m i) ≤
      ∑ i, if M < d i then d i * m i else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> simp [mul_le_mul_of_nonneg_right (hτ i) (hm i)]
  have hprod := mul_le_mul_of_nonneg_left ht hM0.le
  have hcancel : M * (C / M ^ 2) = C / M := by field_simp
  rw [hcancel] at hprod
  calc
    _ ≤ _ := hle.trans he
    _ ≤ C / M + C / M := add_le_add hprod hb
    _ = 2 * C / M := by ring

end Proof
