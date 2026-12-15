module

public import Proof.OperatorCalculusLimits
public import Spectral
import Mathlib.Tactic

set_option linter.style.header false

/-! Compact Cayley-parameter calculi for representing PVMs and canonical spectral measures. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem cayley_den_ne_zero (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp at hh

theorem cayleyCoordinate_norm_eq_one (t : ℝ) : ‖cayleyCoordinate t‖ = 1 := by
  rw [cayleyCoordinate, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr (cayley_den_ne_zero t))]
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [Complex.normSq_apply]

theorem cayleyCoordinate_relation_operator (t : ℝ) :
    (t : ℂ) * (1 - cayleyCoordinate t) = Complex.I * (1 + cayleyCoordinate t) := by
  dsimp [cayleyCoordinate]
  field_simp [cayley_den_ne_zero t]
  ring

noncomputable def canonicalPVM (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) : PVM E :=
  inverseCayleyPVM (cayleyTransform A hA)
    (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp (cayleyTransform_unitary A hA)).1

theorem canonicalPVM_integral_cayley (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    (canonicalPVM A hA).integral cayleyCoordinate cayleyCoordinate_measurable
      cayleyCoordinate_bounded = cayleyTransform A hA :=
  inverseCayleyPVM_integral_cayleyCoordinate _ _ (cayleyTransform_unitary A hA)
    (one_not_mem_eigenvalues_cayleyTransform A hA)

theorem canonicalPVM_coordinate (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    (canonicalPVM A hA).unboundedIntegral ((↑) : ℝ → ℂ)
      Complex.continuous_ofReal.measurable = A := by
  let P := canonicalPVM A hA
  let B := P.unboundedIntegral ((↑) : ℝ → ℂ) Complex.continuous_ofReal.measurable
  have hle : A ≤ B := P.selfAdjoint_le_coordinate_unboundedIntegral_of_cayley A hA
    cayleyCoordinate cayleyCoordinate_measurable cayleyCoordinate_bounded
    cayleyCoordinate_relation_operator (canonicalPVM_integral_cayley A hA)
  exact eq_of_selfAdjoint_le_formalSelfAdjoint A B hA hle P.coordinate_unboundedIntegral_isFormalAdjoint

theorem canonicalPVM_represents (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    (canonicalPVM A hA).Represents A :=
  PVM.represents_of_unboundedIntegral_eq _ _ (canonicalPVM_coordinate A hA)

abbrev CayleyCircle := Metric.sphere (0 : ℂ) 1

instance : CompactSpace CayleyCircle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) 1)

noncomputable def circlePoint (t : ℝ) : CayleyCircle :=
  ⟨cayleyCoordinate t, by simpa only [Metric.mem_sphere, dist_zero_right] using
    cayleyCoordinate_norm_eq_one t⟩

theorem circlePoint_measurable : Measurable circlePoint := by
  exact cayleyCoordinate_measurable.subtype_mk


def circleGenerator : C(CayleyCircle, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def circleFunction (f : C(CayleyCircle, ℂ)) : ℝ → ℂ := fun t => f (circlePoint t)

theorem circleFunction_measurable (f : C(CayleyCircle, ℂ)) : Measurable (circleFunction f) :=
  f.continuous.measurable.comp circlePoint_measurable

theorem circleFunction_norm_le (f : C(CayleyCircle, ℂ)) (t : ℝ) :
    ‖circleFunction f t‖ ≤ ‖f‖ := f.norm_coe_le_norm _

set_option backward.isDefEq.respectTransparency false in
noncomputable def circleCalculus (P : PVM E) : C(CayleyCircle, ℂ) →ₐ[ℂ] (E →L[ℂ] E) where
  toFun f := P.integral (circleFunction f) (circleFunction_measurable f)
    ⟨‖f‖, circleFunction_norm_le f⟩
  map_zero' := by
    change P.integral (fun _ : ℝ => (0 : ℂ)) _ _ = 0
    simpa only [zero_smul] using P.integral_const_eq (0 : ℂ)
  map_one' := by
    change P.integral (fun _ : ℝ => (1 : ℂ)) _ _ = 1
    simpa only [one_smul] using P.integral_const_eq (1 : ℂ)
  map_add' f g := by
    have hh := P.integral_sub (circleFunction (f + g)) (circleFunction g)
      (circleFunction_measurable _) (circleFunction_measurable _)
      ⟨‖f + g‖, circleFunction_norm_le _⟩ ⟨‖g‖, circleFunction_norm_le _⟩
      (by refine ⟨‖f + g‖ + ‖g‖, fun t => ?_⟩
          exact (norm_sub_le _ _).trans (add_le_add (circleFunction_norm_le _ _) (circleFunction_norm_le _ _)))
    have he : circleFunction (f + g) - circleFunction g = circleFunction f := by
      funext t
      simp [circleFunction]
    have hh' : P.integral (circleFunction f) (circleFunction_measurable f)
        ⟨‖f‖, circleFunction_norm_le f⟩ =
        P.integral (circleFunction (f + g)) (circleFunction_measurable _) ⟨‖f + g‖, circleFunction_norm_le _⟩ -
        P.integral (circleFunction g) (circleFunction_measurable _) ⟨‖g‖, circleFunction_norm_le _⟩ := by
      simpa only [he] using hh
    exact (eq_sub_iff_add_eq.mp hh').symm
  map_mul' f g := by
    exact P.integral_mul (circleFunction f) (circleFunction g)
      (circleFunction_measurable _) (circleFunction_measurable _)
      ⟨‖f‖, circleFunction_norm_le _⟩ ⟨‖g‖, circleFunction_norm_le _⟩
      ⟨‖f * g‖, fun t => by simpa only [circleFunction, Pi.mul_apply, ContinuousMap.mul_apply]
        using circleFunction_norm_le (f * g) t⟩
  commutes' c := by
    change P.integral (fun _ : ℝ => c) _ _ = algebraMap ℂ (E →L[ℂ] E) c
    rw [P.integral_const_eq]
    rfl

theorem circleCalculus_norm_le (P : PVM E) (f : C(CayleyCircle, ℂ)) :
    ‖circleCalculus P f‖ ≤ ‖f‖ := P.norm_integral_le _ _ (circleFunction_norm_le f)

theorem circleCalculus_generator (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    circleCalculus (canonicalPVM A hA) circleGenerator = cayleyTransform A hA :=
  canonicalPVM_integral_cayley A hA

theorem circleGenerator_mul_star : circleGenerator * star circleGenerator = 1 := by
  ext z
  have hz : ‖(z : ℂ)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z.property
  change (z : ℂ) * star (z : ℂ) = 1
  simp [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]

theorem circleCalculus_star_generator (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    circleCalculus (canonicalPVM A hA) (star circleGenerator) = star (cayleyTransform A hA) := by
  let φ := circleCalculus (canonicalPVM A hA)
  let U := cayleyTransform A hA
  have hunit := cayleyTransform_unitary A hA
  have hprod : φ (star circleGenerator) * U = 1 := by
    change φ (star circleGenerator) * cayleyTransform A hA = 1
    rw [← circleCalculus_generator A hA]
    change φ (star circleGenerator) * φ circleGenerator = 1
    rw [← map_mul, mul_comm (star circleGenerator), circleGenerator_mul_star, map_one]
  change φ (star circleGenerator) = star U
  calc
    _ = φ (star circleGenerator) * (U * star U) := by
      rw [Unitary.mul_star_self_of_mem hunit, mul_one]
    _ = (φ (star circleGenerator) * U) * star U := (mul_assoc _ _ _).symm
    _ = star U := by rw [hprod, one_mul]

theorem cayley_eq_resolventPlus (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    cayleyTransform A hA = 1 - (2 * Complex.I) • resolventPlus A hA := by
  rw [resolventPlus, smul_smul, mul_inv_cancel₀ (by simp), one_smul]
  abel

theorem tendsto_strong_star_unitary {ι : Type*} (l : Filter ι)
    (U : ι → E →L[ℂ] E) (U₀ : E →L[ℂ] E)
    (hU : ∀ i, U i ∈ unitary (E →L[ℂ] E)) (hU₀ : U₀ ∈ unitary (E →L[ℂ] E))
    (hlim : ∀ x, Filter.Tendsto (fun i => U i x) l (nhds (U₀ x))) :
    ∀ x, Filter.Tendsto (fun i => star (U i) x) l (nhds (star U₀ x)) := by
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (i) : ‖star (U i) x - star U₀ x‖ = ‖x - U i (star U₀ x)‖ := by
    rw [← ContinuousLinearMap.norm_map_of_mem_unitary (hU i)
      (star (U i) x - star U₀ x), map_sub]
    have hh := congrArg (fun T : E →L[ℂ] E => T x) (Unitary.mul_star_self_of_mem (hU i))
    change U i (star (U i) x) = x at hh
    rw [hh]
  simp_rw [he]
  have hh := congrArg (fun T : E →L[ℂ] E => T x) (Unitary.mul_star_self_of_mem hU₀)
  change U₀ (star U₀ x) = x at hh
  simpa only [hh, sub_self, norm_zero] using
    ((tendsto_const_nhds : Filter.Tendsto (fun _ : ι => x) l (nhds x)).sub (hlim (star U₀ x))).norm

/-- Core convergence yields every continuous calculus on the compact Cayley circle. -/
theorem tendsto_circleCalculus_of_core {ι : Type*} (l : Filter ι)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ι → E →ₗ.[ℂ] E) (hT : ∀ i, IsSelfAdjoint (T i))
    (hdom : ∀ i (x : A.domain), (x : E) ∈ (T i).domain)
    (hcore : ∀ x : A.domain, Filter.Tendsto (fun i => T i ⟨x, hdom i x⟩) l (nhds (A x))) :
    ∀ (f : C(CayleyCircle, ℂ)) (x : E),
      Filter.Tendsto (fun i => circleCalculus (canonicalPVM (T i) (hT i)) f x) l
        (nhds (circleCalculus (canonicalPVM A hA) f x)) := by
  have hres := tendsto_resolventPlus_of_core l A hA T hT hdom hcore
  have hlim : ∀ x, Filter.Tendsto (fun i => cayleyTransform (T i) (hT i) x) l
      (nhds (cayleyTransform A hA x)) := by
    intro x
    simp_rw [cayley_eq_resolventPlus, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, one_apply_eq_self]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.smul (hres x))
  have hstar := tendsto_strong_star_unitary l (fun i => cayleyTransform (T i) (hT i))
    (cayleyTransform A hA) (fun i => cayleyTransform_unitary _ _) (cayleyTransform_unitary A hA) hlim
  apply tendsto_calculus_of_separating_generator l
    (fun i => circleCalculus (canonicalPVM (T i) (hT i))) (circleCalculus (canonicalPVM A hA))
    (fun i => circleCalculus_norm_le _) (circleCalculus_norm_le _) circleGenerator
    Subtype.val_injective
  · simpa only [circleCalculus_generator] using hlim
  · simpa only [circleCalculus_star_generator] using hstar

end Proof.Operator
