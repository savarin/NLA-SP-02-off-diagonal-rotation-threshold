module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: bounded differences of unbounded generators.

public import Spectral.Stone.Calculus

/-! # Relative unitary orbits: bounded velocity and the extension from the dense domain -/

@[expose] public section

open Filter MeasureTheory

namespace StrongContUnitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The relative motion `exp(-itA) exp(itB)`. -/
def relative (U T : StrongContUnitary E) (t : ℝ) : E →L[ℂ] E :=
  U.toFun (-t) * T.toFun t

/-- The everywhere-defined bounded velocity for a bounded generator difference `W = B - A`. -/
def relativeVelocity (U T : StrongContUnitary E) (W : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  Complex.I • (U.toFun (-t) * W * T.toFun t)

theorem norm_relative_apply (U T : StrongContUnitary E) (t : ℝ) (x : E) :
    ‖relative U T t x‖ = ‖x‖ := by
  change ‖U.toFun (-t) (T.toFun t x)‖ = ‖x‖
  rw [ContinuousLinearMap.norm_map_of_mem_unitary (U.isUnitary (-t)),
    ContinuousLinearMap.norm_map_of_mem_unitary (T.isUnitary t)]

theorem norm_relativeVelocity_apply_le (U T : StrongContUnitary E)
    (W : E →L[ℂ] E) (t : ℝ) (x : E) :
    ‖relativeVelocity U T W t x‖ ≤ ‖W‖ * ‖x‖ := by
  change ‖Complex.I • U.toFun (-t) (W (T.toFun t x))‖ ≤ _
  rw [norm_smul, Complex.norm_I, one_mul,
    ContinuousLinearMap.norm_map_of_mem_unitary (U.isUnitary (-t))]
  calc
    ‖W (T.toFun t x)‖ ≤ ‖W‖ * ‖T.toFun t x‖ := W.le_opNorm _
    _ = ‖W‖ * ‖x‖ := by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary (T.isUnitary t)]

theorem continuous_relativeVelocity_apply (U T : StrongContUnitary E)
    (W : E →L[ℂ] E) (x : E) : Continuous (fun t => relativeVelocity U T W t x) := by
  change Continuous (fun t => Complex.I • U.toFun (-t) (W (T.toFun t x)))
  apply continuous_const.smul
  rw [continuous_iff_continuousAt]
  intro t
  exact U.tendsto_apply (continuous_neg.tendsto t)
    ((W.continuous.comp (T.stronglyContinuous x)).tendsto t)

/-- The strong vector integral over a finite interval, as a bounded linear map in the input.
No Bochner integral in the operator-norm topology is taken. -/
noncomputable def relativeVelocityIntegral (U T : StrongContUnitary E)
    (W : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E := by
  let L : E →ₗ[ℂ] E :=
    { toFun := fun x => ∫ s in 0..t, relativeVelocity U T W s x
      map_add' := fun x y => by
        simp only [map_add]
        exact intervalIntegral.integral_add
          ((continuous_relativeVelocity_apply U T W x).intervalIntegrable 0 t)
          ((continuous_relativeVelocity_apply U T W y).intervalIntegrable 0 t)
      map_smul' := fun c x => by
        simp only [map_smul]
        exact intervalIntegral.integral_smul c _ }
  exact L.mkContinuous (‖W‖ * |t|) (by
    intro x
    change ‖∫ s in 0..t, relativeVelocity U T W s x‖ ≤ (‖W‖ * |t|) * ‖x‖
    calc
      ‖∫ s in 0..t, relativeVelocity U T W s x‖ ≤ (‖W‖ * ‖x‖) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun s _ => norm_relativeVelocity_apply_le U T W s x)
      _ = (‖W‖ * |t|) * ‖x‖ := by rw [sub_zero]; ring)

variable (U T : StrongContUnitary E) (W : E →L[ℂ] E)
variable (hdom : U.generator.domain = T.generator.domain)
variable (hdiff : ∀ (y : E) (hU : y ∈ U.generator.domain) (hT : y ∈ T.generator.domain),
  T.generator ⟨y, hT⟩ - U.generator ⟨y, hU⟩ = W y)

include hdom hdiff

/-- The fundamental theorem of calculus first applies on the common generator domain. -/
theorem relative_sub_eq_integral_on_domain (x : U.generator.domain) (t : ℝ) :
    relative U T t (x : E) - (x : E) =
      ∫ s in 0..t, relativeVelocity U T W s (x : E) := by
  symm
  calc
    (∫ s in 0..t, relativeVelocity U T W s (x : E)) =
        relative U T t (x : E) - relative U T 0 (x : E) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro s _
        exact relative_hasDerivAt_on_domain U T W hdom hdiff x s
      · exact (continuous_relativeVelocity_apply U T W (x : E)).intervalIntegrable 0 t
    _ = relative U T t (x : E) - (x : E) := by
      simp only [relative, neg_zero, U.zero, T.zero, one_mul, one_apply_eq_self]

/-- Duhamel's identity holds for every vector, by continuity in the input and density.
This includes vectors outside the unbounded generator domain. -/
theorem relative_sub_eq_integral (x : E) (t : ℝ) :
    relative U T t x - x = ∫ s in 0..t, relativeVelocity U T W s x := by
  have hdense : DenseRange (fun x : U.generator.domain => (x : E)) :=
    U.generator_isSelfAdjoint.dense_domain.denseRange_subtypeVal
  have heq : (fun x : E => relative U T t x - x) = relativeVelocityIntegral U T W t := by
    apply hdense.equalizer
      ((relative U T t).continuous.sub continuous_id)
      (relativeVelocityIntegral U T W t).continuous
    funext y
    exact relative_sub_eq_integral_on_domain U T W hdom hdiff y t
  exact congrFun heq x

/-- A bounded generator difference makes the relative orbit differentiable on every vector. -/
theorem relative_hasDerivAt (x : E) (t : ℝ) :
    HasDerivAt (fun s => relative U T s x) (relativeVelocity U T W t x) t := by
  have hcont := continuous_relativeVelocity_apply U T W x
  have hint : HasDerivAt (fun t : ℝ => ∫ s in 0..t, relativeVelocity U T W s x)
      (relativeVelocity U T W t x) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hfun : (fun s => relative U T s x) =
      (fun s => (∫ r in 0..s, relativeVelocity U T W r x) + x) := by
    funext s
    exact sub_eq_iff_eq_add.mp (relative_sub_eq_integral U T W hdom hdiff x s)
  rw [hfun]
  exact hint.add_const x

/-- The displacement estimate needed for the quadratic scalar bound. -/
theorem norm_relative_sub_le (x : E) (t : ℝ) :
    ‖relative U T t x - x‖ ≤ (‖W‖ * |t|) * ‖x‖ := by
  rw [relative_sub_eq_integral U T W hdom hdiff]
  calc
    ‖∫ s in 0..t, relativeVelocity U T W s x‖ ≤ (‖W‖ * ‖x‖) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => norm_relativeVelocity_apply_le U T W s x)
    _ = (‖W‖ * |t|) * ‖x‖ := by rw [sub_zero]; ring

end StrongContUnitary
