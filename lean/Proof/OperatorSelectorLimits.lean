module

public import Proof.OperatorBoundedCalculus
public import Proof.OperatorSharpness
import Mathlib.Tactic

set_option linter.style.header false

/-! Spectral selection passes through strong convergence without an extra spectrum hypothesis. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem integral_zero_ae (P : PVM E) (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∃ C, ∀ t, ‖f t‖ ≤ C) (hz : P.integral f hf hb = 0) (x : E) :
    ∀ᵐ t ∂P.scalarMeasure x, f t = 0 := by
  have hid := P.ofReal_norm_sq_integral f hf hb x
  rw [hz, zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero] at hid
  have ha := (lintegral_eq_zero_iff (hf.nnNorm.pow_const 2).coe_nnreal_ennreal).mp hid.symm
  filter_upwards [ha] with t ht
  have hs : ‖f t‖ ^ 2 = 0 := by
    have h := congrArg ENNReal.toReal ht
    simpa using h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f t)])

theorem complexIndicator_measurable {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (complexIndicator S) := by
  exact measurable_const.indicator hS

theorem complexIndicator_bounded (S : Set ℝ) : ∃ C : ℝ, ∀ t, ‖complexIndicator S t‖ ≤ C := by
  refine ⟨1, fun t => ?_⟩
  by_cases h : t ∈ S <;> simp [complexIndicator, Set.indicator, h]

theorem integral_complexIndicator_eq_proj (P : PVM E) (S : Set ℝ) (hS : MeasurableSet S) :
    P.integral (complexIndicator S) (complexIndicator_measurable hS) (complexIndicator_bounded S) =
      P.proj S := by
  let g := SimpleFunc.piecewise S hS (SimpleFunc.const ℝ (1 : ℂ)) (SimpleFunc.const ℝ 0)
  have hg : ∀ t, ‖g t‖ ≤ 1 := by
    intro t
    simp only [g, SimpleFunc.piecewise_apply, SimpleFunc.const_apply]
    split_ifs <;> norm_num
  have he : (g : ℝ → ℂ) = complexIndicator S := by
    funext t
    simp [g, SimpleFunc.piecewise_apply, complexIndicator, Set.indicator]
  have hh : P.integral g g.measurable ⟨1, hg⟩ = P.proj S := by
    rw [P.integral_simpleFunc]
    exact (P.simpleIntegral_piecewise_const S hS 1).trans (one_smul ℂ _)
  simpa only [he] using hh

/-- A selector with an idempotent integral agrees with a prescribed window whenever the scalar
idempotence equation forces its value to be that window's indicator. -/
theorem integral_idempotent_eq_proj (P : PVM E) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hselect : ∀ t, f t * f t = f t → f t = if t ∈ S then 1 else 0)
    (hid : P.integral f hf ⟨C, hb⟩ * P.integral f hf ⟨C, hb⟩ =
      P.integral f hf ⟨C, hb⟩) :
    P.integral f hf ⟨C, hb⟩ = P.proj S := by
  have hprod : ∀ t, ‖f t * f t‖ ≤ C * C := fun t => by
    rw [norm_mul]
    exact mul_le_mul (hb t) (hb t) (norm_nonneg _) hC
  have hdiff : ∃ M, ∀ t, ‖f t * f t - f t‖ ≤ M :=
    ⟨C * C + C, fun t => (norm_sub_le _ _).trans (add_le_add (hprod t) (hb t))⟩
  have hz : P.integral (fun t => f t * f t - f t) ((hf.mul hf).sub hf) hdiff = 0 := by
    have he : P.integral (fun t => f t * f t - f t) ((hf.mul hf).sub hf) hdiff =
        P.integral (fun t => f t * f t) (hf.mul hf) ⟨C * C, hprod⟩ -
        P.integral f hf ⟨C, hb⟩ := by
      exact P.integral_sub (fun t => f t * f t) f (hf.mul hf) hf ⟨C * C, hprod⟩ ⟨C, hb⟩ hdiff
    have hm : P.integral (fun t => f t * f t) (hf.mul hf) ⟨C * C, hprod⟩ =
        P.integral f hf ⟨C, hb⟩ * P.integral f hf ⟨C, hb⟩ :=
      P.integral_mul f f hf hf ⟨C, hb⟩ ⟨C, hb⟩ ⟨C * C, hprod⟩
    rw [he, hm, hid, sub_self]
  ext x
  rw [← integral_complexIndicator_eq_proj P S hS]
  apply P.integral_apply_congr_ae f (complexIndicator S) hf (complexIndicator_measurable hS)
    ⟨C, hb⟩ (complexIndicator_bounded S)
  filter_upwards [integral_zero_ae P _ _ hdiff hz x] with t ht
  simpa [complexIndicator, Set.indicator] using hselect t (sub_eq_zero.mp ht)

/-- A common operator bound passes to a strong limit. -/
theorem norm_sub_le_of_strong_limit {ι : Type*} (l : Filter ι) [l.NeBot]
    (P Q : E →L[ℂ] E) (Qi : ι → E →L[ℂ] E) (θ : ℝ) (hθ : 0 ≤ θ)
    (hbound : ∀ i, ‖P - Qi i‖ ≤ θ)
    (hlim : ∀ x, Tendsto (fun i => Qi i x) l (nhds (Q x))) :
    ‖P - Q‖ ≤ θ := by
  apply ContinuousLinearMap.opNorm_le_bound _ hθ
  intro x
  have hh := ((tendsto_const_nhds : Tendsto (fun _ : ι => P x) l (nhds (P x))).sub (hlim x)).norm
  apply le_of_tendsto hh
  apply Eventually.of_forall
  intro i
  exact ((P - Qi i).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg x))

/-- The main operator transfer: finite selectors and their common norm bound suffice. -/
theorem projection_bound_of_core_selectors {ι : Type*} (l : Filter ι) [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ι → E →ₗ.[ℂ] E) (hT : ∀ i, IsSelfAdjoint (T i))
    (hdom : ∀ i (x : A.domain), (x : E) ∈ (T i).domain)
    (hcore : ∀ x : A.domain, Tendsto (fun i => T i ⟨x, hdom i x⟩) l (nhds (A x)))
    (f : ℝ → ℂ) (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hselect : ∀ t, f t * f t = f t → f t = if t ∈ S then 1 else 0)
    (hid : ∀ i, let F := (canonicalPVM (T i) (hT i)).integral f hf.measurable ⟨1, hb⟩;
      F * F = F)
    (P : E →L[ℂ] E) (θ : ℝ) (hθ : 0 ≤ θ)
    (hbound : ∀ i, ‖P - (canonicalPVM (T i) (hT i)).integral f hf.measurable ⟨1, hb⟩‖ ≤ θ) :
    ‖P - (canonicalPVM A hA).proj S‖ ≤ θ := by
  let F := (canonicalPVM A hA).integral f hf.measurable ⟨1, hb⟩
  let Fi := fun i => (canonicalPVM (T i) (hT i)).integral f hf.measurable ⟨1, hb⟩
  have hlim : ∀ x, Tendsto (fun i => Fi i x) l (nhds (F x)) :=
    tendsto_bounded_integral_of_core l A hA T hT hdom hcore f hf 1 zero_le_one hb
  have hlim2 := tendsto_strong_mul l Fi Fi F F 1 zero_le_one
    (fun i => (canonicalPVM (T i) (hT i)).norm_integral_le _ _ hb) hlim hlim
  have hFF : F * F = F := by
    ext x
    have hh : Tendsto (fun i => (Fi i * Fi i) x) l (nhds (F x)) := by
      simpa only [show ∀ i, Fi i * Fi i = Fi i from hid] using hlim x
    exact tendsto_nhds_unique (hlim2 x) hh
  have hproj := integral_idempotent_eq_proj (canonicalPVM A hA) f hf.measurable
    1 zero_le_one hb S hS hselect hFF
  rw [← hproj]
  exact norm_sub_le_of_strong_limit l P F Fi θ hθ hbound hlim

end Proof.Operator
