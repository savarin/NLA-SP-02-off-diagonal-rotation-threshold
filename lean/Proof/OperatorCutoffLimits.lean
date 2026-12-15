module

public import Proof.OperatorLimits
import Mathlib.Tactic

set_option linter.style.header false

/-! A three-term cutoff argument for strong convergence, valid for arbitrary filters. -/

@[expose] public section

namespace Proof.Operator

open Filter ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- If the cutoffs converge strongly across operators and approximate identity at the limit,
convergence of the cutoff products implies convergence of the uniformly bounded operators. -/
theorem tendsto_strong_of_cutoffs (l : Filter ι) (F : ι → E →L[ℂ] E) (F₀ : E →L[ℂ] E)
    (K : ℕ → ι → E →L[ℂ] E) (K₀ : ℕ → E →L[ℂ] E) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i, ‖F i‖ ≤ C) (hF₀ : ‖F₀‖ ≤ C)
    (hK : ∀ n x, Tendsto (fun i => K n i x) l (nhds (K₀ n x)))
    (hFK : ∀ n x, Tendsto (fun i => (F i * K n i) x) l (nhds ((F₀ * K₀ n) x)))
    (happrox : ∀ x, Tendsto (fun n => K₀ n x) atTop (nhds x)) :
    ∀ x, Tendsto (fun i => F i x) l (nhds (F₀ x)) := by
  intro x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (8 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (8 * (C + 1)) = ε := by
    dsimp [δ]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (happrox x) δ hδ).exists
  have hKevent := Metric.tendsto_nhds.mp (hK n x) δ hδ
  have hFevent := Metric.tendsto_nhds.mp (hFK n x) (ε / 2) (by linarith)
  filter_upwards [hKevent, hFevent] with i hiK hiF
  rw [dist_eq_norm] at hn hiK hiF ⊢
  have hnear : ‖x - K n i x‖ ≤ ‖K₀ n x - x‖ + ‖K n i x - K₀ n x‖ := by
    rw [norm_sub_rev]
    simpa only [dist_eq_norm, add_comm] using dist_triangle (K n i x) (K₀ n x) x
  have he : F i x - F₀ x = F i (x - K n i x) +
      ((F i * K n i) x - (F₀ * K₀ n) x) + F₀ (K₀ n x - x) := by
    simp only [map_sub, mul_apply_eq_comp]
    abel
  have hleft : ‖F i (x - K n i x)‖ ≤ C * ‖x - K n i x‖ :=
    ((F i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
  have hright : ‖F₀ (K₀ n x - x)‖ ≤ C * ‖K₀ n x - x‖ :=
    (F₀.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF₀ (norm_nonneg _))
  have hsum : ‖F i x - F₀ x‖ ≤ ‖F i (x - K n i x)‖ +
      ‖(F i * K n i) x - (F₀ * K₀ n) x‖ + ‖F₀ (K₀ n x - x)‖ := by
    rw [he]
    calc
      _ ≤ ‖F i (x - K n i x) + ((F i * K n i) x - (F₀ * K₀ n) x)‖ +
          ‖F₀ (K₀ n x - x)‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hnearC := mul_le_mul_of_nonneg_left hnear hC
  have hnC := mul_le_mul_of_nonneg_left hn.le hC
  have hiC := mul_le_mul_of_nonneg_left hiK.le hC
  nlinarith

end Proof.Operator
