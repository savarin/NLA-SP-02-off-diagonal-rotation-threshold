module

public import Proof.OperatorOnePointCalculus
public import Proof.OperatorCutoffLimits
import Mathlib.Tactic

set_option linter.style.header false

/-! Cutoffs extending strong resolvent calculus to arbitrary bounded continuous real functions. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open Filter MeasureTheory ContinuousLinearMap OnePoint
open scoped OnePoint ZeroAtInfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def poleCoordinate : C(OnePoint ℝ, ℝ) where
  toFun z := (1 + (cayleyOnePoint z).re) / 2
  continuous_toFun := by fun_prop

theorem poleCoordinate_bounds (z : OnePoint ℝ) : 0 ≤ poleCoordinate z ∧ poleCoordinate z ≤ 1 := by
  have hn : ‖cayleyOnePoint z‖ = 1 := by
    induction z using OnePoint.rec <;> simp [cayleyCoordinate_norm_eq_one]
  have hr := Complex.abs_re_le_norm (cayleyOnePoint z)
  rw [hn] at hr
  have hh := abs_le.mp hr
  dsimp [poleCoordinate]
  constructor <;> linarith

theorem poleCoordinate_lt_one (t : ℝ) : poleCoordinate (t : OnePoint ℝ) < 1 := by
  have hle := (poleCoordinate_bounds (t : OnePoint ℝ)).2
  by_contra h
  have he : poleCoordinate (t : OnePoint ℝ) = 1 := le_antisymm hle (le_of_not_gt h)
  have hre : (cayleyCoordinate t).re = 1 := by
    change (1 + (cayleyCoordinate t).re) / 2 = 1 at he
    linarith
  have hsq : (cayleyCoordinate t).re ^ 2 + (cayleyCoordinate t).im ^ 2 = 1 := by
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, cayleyCoordinate_norm_eq_one]
    norm_num
  have him : (cayleyCoordinate t).im = 0 := by nlinarith
  apply cayleyCoordinate_ne_one t
  apply Complex.ext <;> simp [hre, him]

def operatorCutoff (n : ℕ) : C(OnePoint ℝ, ℂ) where
  toFun z := ((1 - poleCoordinate z ^ (n + 1) : ℝ) : ℂ)
  continuous_toFun := by fun_prop

@[simp] theorem operatorCutoff_infty (n : ℕ) : operatorCutoff n ∞ = 0 := by
  simp [operatorCutoff, poleCoordinate]

theorem operatorCutoff_norm_le (n : ℕ) (z : OnePoint ℝ) : ‖operatorCutoff n z‖ ≤ 1 := by
  have hb := poleCoordinate_bounds z
  have hp0 := pow_nonneg hb.1 (n + 1)
  have hp1 : poleCoordinate z ^ (n + 1) ≤ 1 := pow_le_one₀ hb.1 hb.2
  change ‖((1 - poleCoordinate z ^ (n + 1) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

theorem operatorCutoff_tendsto (t : ℝ) :
    Tendsto (fun n => operatorCutoff n (t : OnePoint ℝ)) atTop (nhds 1) := by
  have hb := poleCoordinate_bounds (t : OnePoint ℝ)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hb.1 (poleCoordinate_lt_one t)
  have hps : Tendsto (fun n : ℕ => poleCoordinate (t : OnePoint ℝ) ^ (n + 1)) atTop (nhds 0) := by
    simpa only [pow_succ, zero_mul] using hp.mul_const (poleCoordinate (t : OnePoint ℝ))
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hps
  change Tendsto (fun n : ℕ => ((1 - poleCoordinate (t : OnePoint ℝ) ^ (n + 1) : ℝ) : ℂ))
    atTop (nhds 1)
  simpa only [Function.comp_def, sub_zero, Complex.ofReal_one] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp hh

theorem tendsto_cutoff_integral (P : PVM E) (x : E) :
    Tendsto (fun n => onePointCalculus P (operatorCutoff n) x) atTop (nhds x) := by
  have hh := P.tendsto_integral_of_ae_tendsto
    (fun n t => operatorCutoff n (t : OnePoint ℝ)) (fun _ => (1 : ℂ))
    (fun n => (operatorCutoff n).continuous.measurable.comp OnePoint.continuous_coe.measurable)
    measurable_const 1 zero_le_one (fun n t => operatorCutoff_norm_le n _) (by simp)
    x (ae_of_all _ operatorCutoff_tendsto)
  rw [P.integral_const_eq, one_smul, one_apply_eq_self] at hh
  exact hh

/-- Continuous functions vanishing at infinity are already included in the compactified calculus. -/
theorem tendsto_C0_integral_of_core {ι : Type*} (l : Filter ι)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ι → E →ₗ.[ℂ] E) (hT : ∀ i, IsSelfAdjoint (T i))
    (hdom : ∀ i (x : A.domain), (x : E) ∈ (T i).domain)
    (hcore : ∀ x : A.domain, Tendsto (fun i => T i ⟨x, hdom i x⟩) l (nhds (A x)))
    (f : C₀(ℝ, ℂ)) (x : E) :
    Tendsto (fun i => (canonicalPVM (T i) (hT i)).integral f f.continuous.measurable
      ⟨‖f‖, f.toBCF.norm_coe_le_norm⟩ x) l
      (nhds ((canonicalPVM A hA).integral f f.continuous.measurable ⟨‖f‖, f.toBCF.norm_coe_le_norm⟩ x)) := by
  have hh := tendsto_onePointCalculus_of_core l A hA T hT hdom hcore f.toOnePoint x
  exact hh

noncomputable def cutoffProduct (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hbound : ∀ t, ‖f t‖ ≤ C) (n : ℕ) : C₀(ℝ, ℂ) where
  toFun t := f t * operatorCutoff n (t : OnePoint ℝ)
  continuous_toFun := hf.mul ((operatorCutoff n).continuous.comp OnePoint.continuous_coe)
  zero_at_infty' := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hc : Tendsto (fun t : ℝ => operatorCutoff n (t : OnePoint ℝ)) (cocompact ℝ) (nhds 0) := by
      simpa only [coclosedCompact_eq_cocompact, operatorCutoff_infty] using
        (OnePoint.continuous_iff _).mp (operatorCutoff n).continuous |>.1
    apply squeeze_zero (fun t => norm_nonneg _)
      (fun t => by simpa only [norm_mul] using mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _))
    simpa only [norm_zero, mul_zero] using (tendsto_const_nhds.mul hc.norm)

theorem cutoffProduct_integral_eq (P : PVM E) (f : ℝ → ℂ) (hf : Continuous f)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ t, ‖f t‖ ≤ C) (n : ℕ) :
    P.integral (cutoffProduct f hf C hbound n) (cutoffProduct f hf C hbound n).continuous.measurable
      ⟨‖cutoffProduct f hf C hbound n‖, (cutoffProduct f hf C hbound n).toBCF.norm_coe_le_norm⟩ =
      P.integral f hf.measurable ⟨C, hbound⟩ * onePointCalculus P (operatorCutoff n) := by
  exact P.integral_mul f (fun t => operatorCutoff n (t : OnePoint ℝ)) hf.measurable
    ((operatorCutoff n).continuous.measurable.comp OnePoint.continuous_coe.measurable)
    ⟨C, hbound⟩ ⟨1, fun t => operatorCutoff_norm_le n _⟩
    ⟨C, fun t => by
      change ‖f t * operatorCutoff n (t : OnePoint ℝ)‖ ≤ C
      rw [norm_mul]
      calc
        _ ≤ C * 1 := mul_le_mul (hbound t) (operatorCutoff_norm_le n _) (norm_nonneg _) hC
        _ = C := mul_one _⟩

/-- The bounded continuous functional calculus converges strongly under core convergence,
for an arbitrary directed net of self-adjoint operators. -/
theorem tendsto_bounded_integral_of_core {ι : Type*} (l : Filter ι)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ι → E →ₗ.[ℂ] E) (hT : ∀ i, IsSelfAdjoint (T i))
    (hdom : ∀ i (x : A.domain), (x : E) ∈ (T i).domain)
    (hcore : ∀ x : A.domain, Tendsto (fun i => T i ⟨x, hdom i x⟩) l (nhds (A x)))
    (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ t, ‖f t‖ ≤ C) :
    ∀ x : E, Tendsto (fun i => (canonicalPVM (T i) (hT i)).integral f hf.measurable ⟨C, hbound⟩ x)
      l (nhds ((canonicalPVM A hA).integral f hf.measurable ⟨C, hbound⟩ x)) := by
  let P := canonicalPVM A hA
  let Pi := fun i => canonicalPVM (T i) (hT i)
  let F := fun i => (Pi i).integral f hf.measurable ⟨C, hbound⟩
  let F₀ := P.integral f hf.measurable ⟨C, hbound⟩
  let K := fun n i => onePointCalculus (Pi i) (operatorCutoff n)
  let K₀ := fun n => onePointCalculus P (operatorCutoff n)
  have hK : ∀ n x, Tendsto (fun i => K n i x) l (nhds (K₀ n x)) := by
    intro n x
    exact tendsto_onePointCalculus_of_core l A hA T hT hdom hcore (operatorCutoff n) x
  have hFK : ∀ n x, Tendsto (fun i => (F i * K n i) x) l (nhds ((F₀ * K₀ n) x)) := by
    intro n x
    have hh := tendsto_C0_integral_of_core l A hA T hT hdom hcore
      (cutoffProduct f hf C hbound n) x
    simp_rw [cutoffProduct_integral_eq _ f hf C hC hbound n] at hh
    exact hh
  exact tendsto_strong_of_cutoffs l F F₀ K K₀ C hC (fun i => (Pi i).norm_integral_le _ _ hbound)
    (P.norm_integral_le _ _ hbound) hK hFK (tendsto_cutoff_integral P)

end Proof.Operator
