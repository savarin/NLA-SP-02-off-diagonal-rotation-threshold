module

public import Proof.OperatorSelectorLimits
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

set_option linter.style.header false

/-! A continuous selector for the old-set half-gap window. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open scoped Classical

noncomputable def realWindowSelector (S : Set ℝ) (d δ t : ℝ) : ℝ :=
  min 1 (max 0 ((d - δ - Metric.infDist t S) / (d - 2 * δ)))

noncomputable def windowSelector (S : Set ℝ) (d δ t : ℝ) : ℂ :=
  realWindowSelector S d δ t

theorem windowSelector_continuous (S : Set ℝ) (d δ : ℝ) :
    Continuous (windowSelector S d δ) := by
  unfold windowSelector realWindowSelector
  fun_prop

theorem realWindowSelector_bounds (S : Set ℝ) (d δ t : ℝ) :
    0 ≤ realWindowSelector S d δ t ∧ realWindowSelector S d δ t ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem windowSelector_norm_le (S : Set ℝ) (d δ t : ℝ) :
    ‖windowSelector S d δ t‖ ≤ 1 := by
  rw [windowSelector, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (realWindowSelector_bounds S d δ t).1]
  exact (realWindowSelector_bounds S d δ t).2

theorem windowSelector_eq_one (S : Set ℝ) (d δ t : ℝ) (hδ : δ < d / 2)
    (ht : Metric.infDist t S ≤ δ) : windowSelector S d δ t = 1 := by
  have hden : 0 < d - 2 * δ := by linarith
  have hq : 1 ≤ (d - δ - Metric.infDist t S) / (d - 2 * δ) := by
    rw [le_div_iff₀ hden]
    linarith
  simp only [windowSelector, realWindowSelector,
    min_eq_left (hq.trans (le_max_right _ _)), Complex.ofReal_one]

theorem windowSelector_eq_zero (S : Set ℝ) (d δ t : ℝ) (hδ : δ < d / 2)
    (ht : d - δ ≤ Metric.infDist t S) : windowSelector S d δ t = 0 := by
  have hden : 0 < d - 2 * δ := by linarith
  have hq : (d - δ - Metric.infDist t S) / (d - 2 * δ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  simp [windowSelector, realWindowSelector, max_eq_left hq]

/-- The only scalar idempotent values of the strict transition select exactly the open window. -/
theorem windowSelector_idempotent (S : Set ℝ) (hS : S.Nonempty)
    (d δ : ℝ) (hδ : δ < d / 2) (t : ℝ)
    (hid : windowSelector S d δ t * windowSelector S d δ t = windowSelector S d δ t) :
    windowSelector S d δ t = if t ∈ Proof.openNeighborhood S (d / 2) then 1 else 0 := by
  have hden : 0 < d - 2 * δ := by linarith
  have hwin : t ∈ Proof.openNeighborhood S (d / 2) ↔ Metric.infDist t S < d / 2 := by
    simp only [Proof.openNeighborhood, Set.mem_setOf_eq, Metric.infDist_lt_iff hS, Real.dist_eq]
  by_cases hlow : Metric.infDist t S ≤ δ
  · rw [windowSelector_eq_one S d δ t hδ hlow, ite_eq_left (hwin.mpr (hlow.trans_lt hδ))]
  by_cases hhigh : d - δ ≤ Metric.infDist t S
  · rw [windowSelector_eq_zero S d δ t hδ hhigh, ite_eq_right (by rw [hwin]; linarith)]
  have hq0 : 0 < (d - δ - Metric.infDist t S) / (d - 2 * δ) := by
    apply div_pos <;> linarith
  have hq1 : (d - δ - Metric.infDist t S) / (d - 2 * δ) < 1 := by
    rw [div_lt_one hden]
    linarith
  have he : realWindowSelector S d δ t * realWindowSelector S d δ t =
      realWindowSelector S d δ t := by
    have hh := congrArg Complex.re hid
    simpa only [windowSelector, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] using hh
  have hval : realWindowSelector S d δ t =
      (d - δ - Metric.infDist t S) / (d - 2 * δ) := by
    simp [realWindowSelector, max_eq_right hq0.le, min_eq_right hq1.le]
  rw [hval] at he
  exfalso
  nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]

/-- One selector from the full old set works on eigenvalues localized near any finite old labels. -/
theorem windowSelector_on_localized (σ τ S T : Set ℝ) (hσ : σ.Nonempty)
    (hS : S ⊆ σ) (hT : T ⊆ τ) (d δ : ℝ) (hδ : δ < d / 2)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) (r : ℝ)
    (hloc : (∃ s ∈ S, |r - s| ≤ δ) ∨ ∃ t ∈ T, |r - t| ≤ δ) :
    windowSelector σ d δ r = if r ∈ Proof.openNeighborhood S (d / 2) then 1 else 0 := by
  rcases hloc with ⟨s, hs, hrs⟩ | ⟨t, ht, hrt⟩
  · have hin : r ∈ Proof.openNeighborhood S (d / 2) := ⟨s, hs, hrs.trans_lt hδ⟩
    rw [ite_eq_left hin]
    apply windowSelector_eq_one σ d δ r hδ
    exact (Metric.infDist_le_dist_of_mem (hS hs)).trans (by simpa [Real.dist_eq] using hrs)
  · have hdist : d - δ ≤ Metric.infDist r σ := by
      apply (Metric.le_infDist hσ).2
      intro s hs
      have htri := abs_sub_le s r t
      rw [abs_sub_comm s r] at htri
      have hgap := hsep s hs t (hT ht)
      simpa only [Real.dist_eq] using (show d - δ ≤ |r - s| by linarith)
    have hn : r ∉ Proof.openNeighborhood S (d / 2) := by
      rintro ⟨s, hs, hrs⟩
      have hh : Metric.infDist r σ ≤ |r - s| := by
        simpa only [Real.dist_eq] using Metric.infDist_le_dist_of_mem (hS hs)
      linarith
    rw [ite_eq_right hn]
    exact windowSelector_eq_zero σ d δ r hδ hdist

end Proof.Operator
