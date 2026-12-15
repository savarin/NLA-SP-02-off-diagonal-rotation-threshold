module

public import Proof.OperatorBoundedCalculus
public import Proof.OperatorSupport
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite simple functions whose values retain the two old spectral labels. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open Filter MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Squared-error dominated convergence for bounded approximants of an unbounded integral. -/
theorem tendsto_integral_unbounded_of_dominated (P : PVM E)
    (g : ℝ → ℂ) (hg : Measurable g) (x : (P.unboundedIntegral g hg).domain)
    (f : ℕ → ℝ → ℂ) (hf : ∀ n, Measurable (f n))
    (hb : ∀ n, ∃ C, ∀ t, ‖f n t‖ ≤ C)
    (D : ℝ → ℝ≥0∞) (hD : (∫⁻ t, D t ∂P.scalarMeasure (x : E)) ≠ ⊤)
    (hbound : ∀ n, ∀ᵐ t ∂P.scalarMeasure (x : E),
      (↑(‖f n t - g t‖₊ ^ 2) : ℝ≥0∞) ≤ D t)
    (hlim : ∀ᵐ t ∂P.scalarMeasure (x : E),
      Tendsto (fun n => f n t) atTop (nhds (g t))) :
    Tendsto (fun n => P.integral (f n) (hf n) (hb n) (x : E)) atTop
      (nhds (P.unboundedIntegral g hg x)) := by
  have hh := tendsto_lintegral_of_dominated_convergence
    (μ := P.scalarMeasure (x : E))
    (F := fun n t => (↑(‖f n t - g t‖₊ ^ 2) : ℝ≥0∞))
    (f := fun _ => 0) D
    (fun n => (((hf n).sub hg).nnNorm.pow_const 2).coe_nnreal_ennreal)
    hbound hD (by
      filter_upwards [hlim] with t ht
      have he := (ht.sub_const (g t)).nnNorm.pow 2
      simpa only [Function.comp_def, sub_self, nnNorm_zero, zero_pow (by decide : 2 ≠ 0),
        ENNReal.coe_zero] using! ENNReal.continuous_coe.continuousAt.tendsto.comp he)
  simp only [lintegral_zero] at hh
  have hsq : Tendsto (fun n => ENNReal.ofReal
      (‖P.integral (f n) (hf n) (hb n) (x : E) - P.unboundedIntegral g hg x‖ ^ 2))
      atTop (nhds 0) := by
    convert hh using 1
    funext n
    simpa only [ENNReal.coe_pow] using
      P.ofReal_norm_sq_integral_sub_unboundedIntegral (f n) (hf n) (hb n) g hg x
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsq
  simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] at hr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hr

def labelApprox (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) (n : ℕ) : SimpleFunc ℝ ℝ :=
  SimpleFunc.piecewise S hS
    (SimpleFunc.approxOn id measurable_id S s₀ hs₀ n)
    (SimpleFunc.approxOn id measurable_id T t₀ ht₀ n)

theorem labelApprox_mem_left (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) (n : ℕ) {t : ℝ} (ht : t ∈ S) :
    labelApprox S T hS s₀ t₀ hs₀ ht₀ n t ∈ S := by
  simp only [labelApprox, SimpleFunc.piecewise_apply, if_pos ht]
  exact SimpleFunc.approxOn_mem measurable_id hs₀ n t

theorem labelApprox_mem_right (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) (n : ℕ) {t : ℝ} (ht : t ∉ S) :
    labelApprox S T hS s₀ t₀ hs₀ ht₀ n t ∈ T := by
  simp only [labelApprox, SimpleFunc.piecewise_apply, if_neg ht]
  exact SimpleFunc.approxOn_mem measurable_id ht₀ n t

theorem labelApprox_tendsto (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) {t : ℝ} (ht : t ∈ S ∪ T) :
    Tendsto (fun n => labelApprox S T hS s₀ t₀ hs₀ ht₀ n t) atTop (nhds t) := by
  by_cases h : t ∈ S
  · simp only [labelApprox, SimpleFunc.piecewise_apply, if_pos h]
    exact SimpleFunc.tendsto_approxOn measurable_id hs₀ (subset_closure h)
  · simp only [labelApprox, SimpleFunc.piecewise_apply, if_neg h]
    exact SimpleFunc.tendsto_approxOn measurable_id ht₀ (subset_closure (ht.resolve_left h))

theorem labelApprox_error_le (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) (n : ℕ) (t : ℝ) :
    ‖labelApprox S T hS s₀ t₀ hs₀ ht₀ n t - t‖ ≤ ‖t‖ + max ‖s₀‖ ‖t₀‖ := by
  have hh (u : ℝ) : ‖t - u‖ ≤ ‖t‖ + ‖u‖ := norm_sub_le _ _
  by_cases h : t ∈ S
  · simp only [labelApprox, SimpleFunc.piecewise_apply, if_pos h]
    exact (show ‖SimpleFunc.approxOn id measurable_id S s₀ hs₀ n t - t‖ ≤ ‖t - s₀‖ from
      SimpleFunc.nnNorm_approxOn_le measurable_id hs₀ t n).trans
      ((hh s₀).trans (add_le_add le_rfl (le_max_left _ _)))
  · simp only [labelApprox, SimpleFunc.piecewise_apply, if_neg h]
    exact (show ‖SimpleFunc.approxOn id measurable_id T t₀ ht₀ n t - t‖ ≤ ‖t - t₀‖ from
      SimpleFunc.nnNorm_approxOn_le measurable_id ht₀ t n).trans
      ((hh t₀).trans (add_le_add le_rfl (le_max_right _ _)))

/-- Every simple multiplier is bounded, with an explicit finite-sum majorant. -/
theorem simpleFunc_bounded {K : Type*} [NormedAddCommGroup K] (f : SimpleFunc ℝ K) :
    ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C := by
  classical
  refine ⟨∑ a ∈ f.range, ‖a‖, fun t => ?_⟩
  exact Finset.single_le_sum (fun a _ => norm_nonneg a) (f.mem_range_self t)

def realSimpleIntegral (P : PVM E) (f : SimpleFunc ℝ ℝ) : E →L[ℂ] E :=
  P.simpleIntegral (f.map Complex.ofReal)

theorem realSimpleIntegral_isSelfAdjoint (P : PVM E) (f : SimpleFunc ℝ ℝ) :
    IsSelfAdjoint (realSimpleIntegral P f) := by
  classical
  rw [realSimpleIntegral, P.simpleIntegral_map]
  apply isSelfAdjoint_sum
  intro a ha
  exact (show IsSelfAdjoint (a : ℂ) by simp [isSelfAdjoint_iff]).smul
    (P.isOrthogonalProjection _ (f.measurableSet_fiber a)).1

theorem realSimpleIntegral_eq_integral (P : PVM E) (f : SimpleFunc ℝ ℝ) :
    realSimpleIntegral P f = P.integral (f.map Complex.ofReal)
      (f.map Complex.ofReal).measurable (simpleFunc_bounded (f.map Complex.ofReal)) := by
  exact (P.integral_simpleFunc (f.map Complex.ofReal) _).symm

/-- The old-labelled finite spectral approximations converge on the coordinate-integral domain. -/
theorem tendsto_realSimpleIntegral_labelApprox (P : PVM E)
    (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T)
    (x : (P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable).domain)
    (hsupport : ∀ᵐ t ∂P.scalarMeasure (x : E), t ∈ S ∪ T) :
    Tendsto (fun n => realSimpleIntegral P (labelApprox S T hS s₀ t₀ hs₀ ht₀ n) (x : E))
      atTop (nhds (P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable x)) := by
  let R := max ‖s₀‖ ‖t₀‖
  have hR : 0 ≤ R := (norm_nonneg s₀).trans (le_max_left _ _)
  let f := fun n => (labelApprox S T hS s₀ t₀ hs₀ ht₀ n).map Complex.ofReal
  let D := fun t : ℝ => (2 : ℝ≥0∞) * (ENNReal.ofReal (R ^ 2) +
    (↑(‖(t : ℂ)‖₊ ^ 2) : ℝ≥0∞))
  have hsqmeas : Measurable (fun t : ℝ => (↑(‖(t : ℂ)‖₊ ^ 2) : ℝ≥0∞)) :=
    (Complex.continuous_ofReal.measurable.nnNorm.pow_const 2).coe_nnreal_ennreal
  have hfinite : (∫⁻ t, D t ∂P.scalarMeasure (x : E)) ≠ ⊤ := by
    dsimp only [D]
    have hm : (∫⁻ t, (2 : ℝ≥0∞) * (ENNReal.ofReal (R ^ 2) +
        (↑(‖(t : ℂ)‖₊ ^ 2) : ℝ≥0∞)) ∂P.scalarMeasure (x : E)) =
        2 * ∫⁻ t, ENNReal.ofReal (R ^ 2) +
        (↑(‖(t : ℂ)‖₊ ^ 2) : ℝ≥0∞) ∂P.scalarMeasure (x : E) := by
      exact lintegral_const_mul 2 (measurable_const.add hsqmeas)
    rw [hm, lintegral_add_left measurable_const, lintegral_const]
    exact (ENNReal.mul_lt_top (by norm_num)
      ((ENNReal.add_lt_top).2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (P.scalarMeasure_lt_top (x : E) Set.univ), x.property⟩)).ne
  have hb (n : ℕ) : ∀ᵐ t ∂P.scalarMeasure (x : E),
      (↑(‖f n t - (t : ℂ)‖₊ ^ 2) : ℝ≥0∞) ≤ D t := by
    apply ae_of_all
    intro t
    have he : ‖f n t - (t : ℂ)‖ ≤ ‖t‖ + R := by
      simpa only [f, SimpleFunc.map_apply, ← Complex.ofReal_sub,
        Complex.norm_real] using labelApprox_error_le S T hS s₀ t₀ hs₀ ht₀ n t
    have hs : ‖f n t - (t : ℂ)‖ ^ 2 ≤ 2 * (R ^ 2 + ‖(t : ℂ)‖ ^ 2) := by
      rw [Complex.norm_real]
      calc
        _ ≤ (‖t‖ + R) ^ 2 := (sq_le_sq₀ (norm_nonneg _)
          (add_nonneg (norm_nonneg _) hR)).2 he
        _ ≤ _ := by nlinarith [sq_nonneg (‖t‖ - R)]
    calc
      (↑(‖f n t - (t : ℂ)‖₊ ^ 2) : ℝ≥0∞) =
          ENNReal.ofReal (‖f n t - (t : ℂ)‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, eNorm_eq_nnNorm,
          ENNReal.coe_pow]
      _ ≤ ENNReal.ofReal (2 * (R ^ 2 + ‖(t : ℂ)‖ ^ 2)) := ENNReal.ofReal_le_ofReal hs
      _ = D t := by
        dsimp only [D]
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_add (sq_nonneg R) (sq_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, eNorm_eq_nnNorm,
          ENNReal.coe_pow]
        norm_num
  have hlim : ∀ᵐ t ∂P.scalarMeasure (x : E),
      Tendsto (fun n => f n t) atTop (nhds (t : ℂ)) := by
    filter_upwards [hsupport] with t ht
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (labelApprox_tendsto S T hS s₀ t₀ hs₀ ht₀ ht)
  have hh := tendsto_integral_unbounded_of_dominated P ((↑) : ℝ → ℂ)
    Complex.continuous_ofReal.measurable x (fun n t => f n t) (fun n => (f n).measurable)
    (fun n => simpleFunc_bounded (f n)) D hfinite hb hlim
  simpa only [realSimpleIntegral_eq_integral] using hh

theorem labelApprox_preimage_left (S T : Set ℝ) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) (hdisj : Disjoint S T) (n : ℕ) :
    (labelApprox S T hS s₀ t₀ hs₀ ht₀ n) ⁻¹' S = S := by
  ext t
  constructor
  · intro ht
    by_contra h
    exact Set.disjoint_left.mp hdisj ht
      (labelApprox_mem_right S T hS s₀ t₀ hs₀ ht₀ n h)
  · exact labelApprox_mem_left S T hS s₀ t₀ hs₀ ht₀ n

/-- The approximations use only old spectral points and converge on dom A. -/
theorem tendsto_labelApprox_on_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P : PVM E) (hP : P.Represents A) (S T : Set ℝ)
    (hspec : operatorSpectrum A ⊆ S ∪ T) (hS : MeasurableSet S) (s₀ t₀ : ℝ)
    (hs₀ : s₀ ∈ S) (ht₀ : t₀ ∈ T) (x : A.domain) :
    Tendsto (fun n => realSimpleIntegral P (labelApprox S T hS s₀ t₀ hs₀ ht₀ n) (x : E))
      atTop (nhds (A x)) := by
  have hcoord := hP.unboundedIntegral_eq hA
  have hxD : (x : E) ∈
      (P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable).domain := by
    rw [hcoord]
    exact x.property
  have hval := (LinearPMap.ext_iff.mp hcoord).2 (hf := hxD) (hg := x.property)
  have hh := tendsto_realSimpleIntegral_labelApprox P S T hS s₀ t₀ hs₀ ht₀ ⟨x, hxD⟩ (by
    filter_upwards [ae_mem_operatorSpectrum A hA P hP (x : E)] with t ht
    exact hspec ht)
  simpa only [hval] using hh

end Proof.Operator
