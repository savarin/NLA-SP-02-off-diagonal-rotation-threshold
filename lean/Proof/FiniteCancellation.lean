module

public import Proof.WeightedCancellation
import Mathlib.Tactic

set_option linter.style.header false

/-! Strict finite reciprocal budgets exclude complete cancellation (finite form of Section 5). -/

@[expose] public section

namespace Proof

open scoped BigOperators

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E]

/-- A strict reciprocal budget permits equality only for the zero coefficient family. -/
theorem strict_weighted_cancellation (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (τ : ℝ) (hτ : 0 < τ) (ξ : I → E) (x : E)
    (hsum : (∑ i, ξ i) = -x) (hrecip : (∑ i, 1 / w i) < 1 / τ)
    (hcost : (∑ i, w i * ‖ξ i‖ ^ 2) ≤ τ * ‖x‖ ^ 2) :
    x = 0 ∧ ∀ i, ξ i = 0 := by
  have hS : 0 ≤ ∑ i, 1 / w i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hw i)).le
  have hSq := weighted_sum_norm_sq_le w hw ξ
  rw [hsum, norm_neg] at hSq
  have hprod : (∑ i, 1 / w i) * τ < 1 := by
    rw [lt_div_iff₀ hτ] at hrecip
    exact hrecip
  have hmult := mul_le_mul_of_nonneg_left hcost hS
  have hxnorm : ‖x‖ = 0 := by
    by_contra hx
    have hxpos : 0 < ‖x‖ ^ 2 := pow_pos (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)) 2
    have hgain := mul_pos (sub_pos.mpr hprod) hxpos
    nlinarith
  have hx : x = 0 := norm_eq_zero.mp hxnorm
  refine ⟨hx, ?_⟩
  have hc₀ : (∑ i, w i * ‖ξ i‖ ^ 2) ≤ 0 := by simpa [hx] using hcost
  intro i
  have hi : w i * ‖ξ i‖ ^ 2 ≤ ∑ j, w j * ‖ξ j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hw j).le (sq_nonneg ‖ξ j‖)) (Finset.mem_univ i)
  have hs : ‖ξ i‖ ^ 2 ≤ 0 := by
    have h : w i * ‖ξ i‖ ^ 2 ≤ w i * 0 := by nlinarith
    exact (mul_le_mul_iff_right₀ (hw i)).mp h
  have hn : ‖ξ i‖ = 0 := by nlinarith [norm_nonneg (ξ i)]
  exact norm_eq_zero.mp hn

/-- Sum the group energy inequalities before using the strict budget at each old spectral point. -/
theorem finite_cancellation_zero {S : Type*} [Fintype S] {J : S → Type*}
    [∀ s, Fintype (J s)] (w : ∀ s, J s → ℝ) (hw : ∀ s i, 0 < w s i)
    (τ : S → ℝ) (hτ : ∀ s, 0 < τ s) (ξ : ∀ s, J s → E) (x : S → E)
    (hsum : ∀ s, (∑ i, ξ s i) = -x s)
    (hrecip : ∀ s, (∑ i, 1 / w s i) < 1 / τ s)
    (hcost : (∑ s, ∑ i, w s i * ‖ξ s i‖ ^ 2) ≤ ∑ s, τ s * ‖x s‖ ^ 2) :
    (∀ s, x s = 0) ∧ ∀ s i, ξ s i = 0 := by
  let R : S → ℝ := fun s => (∑ i, w s i * ‖ξ s i‖ ^ 2) - τ s * ‖x s‖ ^ 2
  have hR (s : S) : 0 ≤ R s := by
    have h := weighted_cancellation_of_reciprocal (w s) (hw s) (ξ s) (τ s) (hτ s) (hrecip s).le
    rw [hsum s, norm_neg] at h
    exact sub_nonneg.mpr h
  have htotal : (∑ s, R s) ≤ 0 := by
    dsimp only [R]
    rw [Finset.sum_sub_distrib]
    linarith
  have hzero (s : S) : R s = 0 := by
    have hs := Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ s)
    exact le_antisymm (hs.trans htotal) (hR s)
  have hsite (s : S) : x s = 0 ∧ ∀ i, ξ s i = 0 := by
    apply strict_weighted_cancellation (w s) (hw s) (τ s) (hτ s) (ξ s) (x s) (hsum s) (hrecip s)
    have h := hzero s
    dsimp [R] at h
    linarith
  exact ⟨fun s => (hsite s).1, fun s => (hsite s).2⟩

end Proof
