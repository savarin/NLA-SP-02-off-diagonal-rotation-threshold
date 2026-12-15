module

public import Proof.OperatorCircleCalculus
public import Mathlib.Topology.ContinuousMap.ZeroAtInftyUnitization
import Mathlib.Tactic

set_option linter.style.header false

/-! Strong continuous calculus on the one-point compactification, from core convergence of a net. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open Filter ContinuousLinearMap OnePoint
open scoped OnePoint

instance : MeasurableSpace (OnePoint ℝ) := borel _
instance : BorelSpace (OnePoint ℝ) := ⟨rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem coordinate_den_ne_zero (t : ℝ) : (t : ℂ) + Complex.I ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp at hh

def cayleyContinuousMap : C(ℝ, ℂ) where
  toFun := cayleyCoordinate
  continuous_toFun := (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) coordinate_den_ne_zero

theorem cayleyCoordinate_tendsto_infty :
    Tendsto cayleyCoordinate (coclosedCompact ℝ) (nhds (1 : ℂ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(isCompact_closedBall (0 : ℝ) (2 / ε)).compl_mem_coclosedCompact_of_isClosed
    Metric.isClosed_closedBall] with t ht
  have ht' : 2 / ε < |t| := by
    simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      not_le] using ht
  have hden : |t| ≤ ‖(t : ℂ) + Complex.I‖ := by
    simpa using Complex.abs_re_le_norm ((t : ℂ) + Complex.I)
  have hden0 : 0 < ‖(t : ℂ) + Complex.I‖ := norm_pos_iff.mpr (coordinate_den_ne_zero t)
  have he : cayleyCoordinate t - 1 = (-2 * Complex.I) / ((t : ℂ) + Complex.I) := by
    dsimp [cayleyCoordinate]
    field_simp [coordinate_den_ne_zero t]
    ring
  rw [dist_eq_norm, he, norm_div]
  have hn : ‖(-2 : ℂ) * Complex.I‖ = (2 : ℝ) := by simp
  rw [hn, div_lt_iff₀ hden0]
  have hh := (div_lt_iff₀ hε).mp ht'
  nlinarith

def cayleyOnePoint : C(OnePoint ℝ, ℂ) :=
  OnePoint.continuousMapMk cayleyContinuousMap 1 cayleyCoordinate_tendsto_infty

@[simp] theorem cayleyOnePoint_coe (t : ℝ) : cayleyOnePoint (t : OnePoint ℝ) = cayleyCoordinate t := rfl
@[simp] theorem cayleyOnePoint_infty : cayleyOnePoint ∞ = 1 := rfl

theorem cayleyCoordinate_ne_one (t : ℝ) : cayleyCoordinate t ≠ 1 := by
  intro h
  have hh := (div_eq_iff (coordinate_den_ne_zero t)).mp h
  have him := congrArg Complex.im hh
  norm_num at him

theorem cayleyCoordinate_injective : Function.Injective cayleyCoordinate := by
  intro s t h
  have hh := (div_eq_div_iff (coordinate_den_ne_zero s) (coordinate_den_ne_zero t)).mp h
  have him := congrArg Complex.im hh
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub,
    Complex.add_im, zero_add, Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero,
    Complex.add_re, add_zero] at him
  linarith

theorem cayleyOnePoint_injective : Function.Injective cayleyOnePoint := by
  intro x y h
  induction x using OnePoint.rec
  · induction y using OnePoint.rec
    · rfl
    · rename_i y
      exact False.elim (cayleyCoordinate_ne_one y h.symm)
  · rename_i x
    induction y using OnePoint.rec
    · exact False.elim (cayleyCoordinate_ne_one x h)
    · rename_i y
      exact congrArg OnePoint.some (cayleyCoordinate_injective h)

theorem cayleyOnePoint_mul_star : cayleyOnePoint * star cayleyOnePoint = 1 := by
  ext z
  induction z using OnePoint.rec
  · simp
  · rename_i t
    change cayleyCoordinate t * star (cayleyCoordinate t) = 1
    simp [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      cayleyCoordinate_norm_eq_one]

def onePointParameter (t : ℝ) : OnePoint ℝ := t

theorem onePointParameter_measurable : Measurable onePointParameter :=
  OnePoint.continuous_coe.measurable

noncomputable def onePointCalculus (P : PVM E) : C(OnePoint ℝ, ℂ) →ₐ[ℂ] (E →L[ℂ] E) :=
  parameterCalculus onePointParameter onePointParameter_measurable P

theorem onePointCalculus_generator (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    onePointCalculus (canonicalPVM A hA) cayleyOnePoint = cayleyTransform A hA :=
  canonicalPVM_integral_cayley A hA

theorem onePointCalculus_star_generator (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    onePointCalculus (canonicalPVM A hA) (star cayleyOnePoint) = star (cayleyTransform A hA) := by
  let φ := onePointCalculus (canonicalPVM A hA)
  let U := cayleyTransform A hA
  have hunit := cayleyTransform_unitary A hA
  have hprod : φ (star cayleyOnePoint) * U = 1 := by
    change φ (star cayleyOnePoint) * cayleyTransform A hA = 1
    rw [← onePointCalculus_generator A hA]
    change φ (star cayleyOnePoint) * φ cayleyOnePoint = 1
    rw [← map_mul, mul_comm (star cayleyOnePoint), cayleyOnePoint_mul_star, map_one]
  change φ (star cayleyOnePoint) = star U
  calc
    _ = φ (star cayleyOnePoint) * (U * star U) := by rw [Unitary.mul_star_self_of_mem hunit, mul_one]
    _ = (φ (star cayleyOnePoint) * U) * star U := (mul_assoc _ _ _).symm
    _ = star U := by rw [hprod, one_mul]

/-- Varying self-adjoint operators converging on a common core have strongly convergent
continuous calculi for every function with a limit at infinity. -/
theorem tendsto_onePointCalculus_of_core {ι : Type*} (l : Filter ι)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ι → E →ₗ.[ℂ] E) (hT : ∀ i, IsSelfAdjoint (T i))
    (hdom : ∀ i (x : A.domain), (x : E) ∈ (T i).domain)
    (hcore : ∀ x : A.domain, Tendsto (fun i => T i ⟨x, hdom i x⟩) l (nhds (A x))) :
    ∀ (f : C(OnePoint ℝ, ℂ)) (x : E),
      Tendsto (fun i => onePointCalculus (canonicalPVM (T i) (hT i)) f x) l
        (nhds (onePointCalculus (canonicalPVM A hA) f x)) := by
  have hres := tendsto_resolventPlus_of_core l A hA T hT hdom hcore
  have hlim : ∀ x, Tendsto (fun i => cayleyTransform (T i) (hT i) x) l
      (nhds (cayleyTransform A hA x)) := by
    intro x
    simp_rw [cayley_eq_resolventPlus, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, one_apply_eq_self]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.smul (hres x))
  have hstar := tendsto_strong_star_unitary l (fun i => cayleyTransform (T i) (hT i))
    (cayleyTransform A hA) (fun i => cayleyTransform_unitary _ _) (cayleyTransform_unitary A hA) hlim
  apply tendsto_calculus_of_separating_generator l
    (fun i => onePointCalculus (canonicalPVM (T i) (hT i))) (onePointCalculus (canonicalPVM A hA))
    (fun i => parameterCalculus_norm_le _ _ _) (parameterCalculus_norm_le _ _ _)
    cayleyOnePoint cayleyOnePoint_injective
  · simpa only [onePointCalculus_generator] using hlim
  · simpa only [onePointCalculus_star_generator] using hstar

end Proof.Operator
