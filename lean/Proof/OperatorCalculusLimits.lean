module

public import Proof.OperatorLimits
public import Spectral.PVM.Convergence
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic

set_option linter.style.header false

/-! Uniform approximation transfers strong convergence of contractive calculi along any filter. -/

@[expose] public section

namespace Proof.Operator

open Filter ContinuousLinearMap

variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [TopologicalSpace X] [CompactSpace X]

/-- Convergence on a uniformly dense collection transfers to its closure, with no sequential
assumption on the approximating operators. -/
theorem tendsto_calculus_of_mem_closure (l : Filter ι)
    (φ : ι → C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E)) (φ₀ : C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E))
    (hφ : ∀ i f, ‖φ i f‖ ≤ ‖f‖) (hφ₀ : ∀ f, ‖φ₀ f‖ ≤ ‖f‖)
    (S : Set C(X, ℂ)) (hS : ∀ f ∈ S, ∀ x, Tendsto (fun i => φ i f x) l (nhds (φ₀ f x)))
    (f : C(X, ℂ)) (hf : f ∈ closure S) (x : E) :
    Tendsto (fun i => φ i f x) l (nhds (φ₀ f x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4 * (‖x‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf δ hδ
  rw [dist_eq_norm] at hfg
  have houter : ‖f - g‖ * ‖x‖ < ε / 4 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (‖x‖ + 1))).mp hfg
    nlinarith [norm_nonneg (f - g), norm_nonneg x]
  have hmid := (Metric.tendsto_nhds.mp (hS g hg x)) (ε / 2) (by linarith)
  filter_upwards [hmid] with i hi
  rw [dist_eq_norm] at hi ⊢
  have he : φ i f x - φ₀ f x = φ i (f - g) x + (φ i g x - φ₀ g x) + φ₀ (g - f) x := by
    simp only [map_sub, sub_apply]
    abel
  have hleft : ‖φ i (f - g) x‖ ≤ ‖f - g‖ * ‖x‖ :=
    ((φ i (f - g)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hφ i _) (norm_nonneg _))
  have hright : ‖φ₀ (g - f) x‖ ≤ ‖f - g‖ * ‖x‖ := by
    rw [norm_sub_rev]
    exact ((φ₀ (g - f)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hφ₀ _) (norm_nonneg _))
  rw [he]
  have hh : ‖φ i (f - g) x + (φ i g x - φ₀ g x) + φ₀ (g - f) x‖ ≤
      ‖φ i (f - g) x‖ + ‖φ i g x - φ₀ g x‖ + ‖φ₀ (g - f) x‖ := by
    calc
      _ ≤ ‖φ i (f - g) x + (φ i g x - φ₀ g x)‖ + ‖φ₀ (g - f) x‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  linarith

/-- The functions whose calculus and conjugate calculus both converge form a star subalgebra. -/
noncomputable def convergentCalculusAlgebra (l : Filter ι)
    (φ : ι → C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E)) (φ₀ : C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E))
    (hφ : ∀ i f, ‖φ i f‖ ≤ ‖f‖) : StarSubalgebra ℂ C(X, ℂ) where
  carrier := {f | (∀ x, Tendsto (fun i => φ i f x) l (nhds (φ₀ f x))) ∧
    (∀ x, Tendsto (fun i => φ i (star f) x) l (nhds (φ₀ (star f) x)))}
  zero_mem' := by
    constructor <;> intro x <;> simp only [map_zero, star_zero, zero_apply] <;>
      exact tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x
      simpa only [map_add, add_apply] using (hf.1 x).add (hg.1 x)
    · intro x
      simpa only [star_add, map_add, add_apply] using (hf.2 x).add (hg.2 x)
  mul_mem' := by
    intro f g hf hg
    constructor
    · intro x
      simpa only [map_mul] using tendsto_strong_mul l (fun i => φ i f) (fun i => φ i g)
        (φ₀ f) (φ₀ g) ‖f‖ (norm_nonneg _) (fun i => hφ i f) hf.1 hg.1 x
    · intro x
      simpa only [star_mul, map_mul] using tendsto_strong_mul l
        (fun i => φ i (star g)) (fun i => φ i (star f))
        (φ₀ (star g)) (φ₀ (star f)) ‖star g‖ (norm_nonneg _)
        (fun i => hφ i _) hg.2 hf.2 x
  algebraMap_mem' := by
    intro c
    constructor <;> intro x
    · simpa only [AlgHom.commutes] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (algebraMap ℂ (E →L[ℂ] E) c) x) l _)
    · have he : star ((algebraMap ℂ C(X, ℂ)) c) = (algebraMap ℂ C(X, ℂ)) (star c) := by
        ext z
        rfl
      simpa only [he, AlgHom.commutes] using
        (tendsto_const_nhds : Tendsto (fun _ : ι => (algebraMap ℂ (E →L[ℂ] E) (star c)) x) l _)
  star_mem' := by
    intro f hf
    exact ⟨hf.2, by simpa only [star_star] using hf.1⟩

/-- Strong convergence on a separating generator and its conjugate suffices for every continuous
function on the compact spectral parameter space. -/
theorem tendsto_calculus_of_separating_generator (l : Filter ι)
    (φ : ι → C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E)) (φ₀ : C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E))
    (hφ : ∀ i f, ‖φ i f‖ ≤ ‖f‖) (hφ₀ : ∀ f, ‖φ₀ f‖ ≤ ‖f‖)
    (z : C(X, ℂ)) (hz : Function.Injective z)
    (hlim : ∀ x, Tendsto (fun i => φ i z x) l (nhds (φ₀ z x)))
    (hlimstar : ∀ x, Tendsto (fun i => φ i (star z) x) l (nhds (φ₀ (star z) x))) :
    ∀ (f : C(X, ℂ)) (x : E), Tendsto (fun i => φ i f x) l (nhds (φ₀ f x)) := by
  let A := convergentCalculusAlgebra l φ φ₀ hφ
  have hzA : z ∈ A := ⟨hlim, hlimstar⟩
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    exact ⟨(z : X → ℂ), ⟨z, hzA, rfl⟩, fun h => hxy (hz h)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  intro f x
  apply tendsto_calculus_of_mem_closure l φ φ₀ hφ hφ₀ (A : Set C(X, ℂ))
    (fun g hg => hg.1) f _ x
  change f ∈ A.topologicalClosure
  rw [htop]
  trivial

section Parameter

variable [MeasurableSpace X] [BorelSpace X]

noncomputable def parameterFunction (κ : ℝ → X) (f : C(X, ℂ)) : ℝ → ℂ := fun t => f (κ t)

theorem parameterFunction_measurable (κ : ℝ → X) (hκ : Measurable κ) (f : C(X, ℂ)) : Measurable (parameterFunction κ f) :=
  f.continuous.measurable.comp hκ

theorem parameterFunction_norm_le (κ : ℝ → X) (f : C(X, ℂ)) (t : ℝ) :
    ‖parameterFunction κ f t‖ ≤ ‖f‖ := f.norm_coe_le_norm _

set_option backward.isDefEq.respectTransparency false in
noncomputable def parameterCalculus (κ : ℝ → X) (hκ : Measurable κ) (P : PVM E) : C(X, ℂ) →ₐ[ℂ] (E →L[ℂ] E) where
  toFun f := P.integral (parameterFunction κ f) (parameterFunction_measurable κ hκ f)
    ⟨‖f‖, parameterFunction_norm_le κ f⟩
  map_zero' := by
    change P.integral (fun _ : ℝ => (0 : ℂ)) _ _ = 0
    simpa only [zero_smul] using P.integral_const_eq (0 : ℂ)
  map_one' := by
    change P.integral (fun _ : ℝ => (1 : ℂ)) _ _ = 1
    simpa only [one_smul] using P.integral_const_eq (1 : ℂ)
  map_add' f g := by
    have hh := P.integral_sub (parameterFunction κ (f + g)) (parameterFunction κ g)
      (parameterFunction_measurable κ hκ _) (parameterFunction_measurable κ hκ _)
      ⟨‖f + g‖, parameterFunction_norm_le κ _⟩ ⟨‖g‖, parameterFunction_norm_le κ _⟩
      (by refine ⟨‖f + g‖ + ‖g‖, fun t => ?_⟩
          exact (norm_sub_le _ _).trans (add_le_add (parameterFunction_norm_le κ _ _) (parameterFunction_norm_le κ _ _)))
    have he : parameterFunction κ (f + g) - parameterFunction κ g = parameterFunction κ f := by
      funext t
      simp [parameterFunction]
    have hh' : P.integral (parameterFunction κ f) (parameterFunction_measurable κ hκ f)
        ⟨‖f‖, parameterFunction_norm_le κ f⟩ =
        P.integral (parameterFunction κ (f + g)) (parameterFunction_measurable κ hκ _) ⟨‖f + g‖, parameterFunction_norm_le κ _⟩ -
        P.integral (parameterFunction κ g) (parameterFunction_measurable κ hκ _) ⟨‖g‖, parameterFunction_norm_le κ _⟩ := by
      simpa only [he] using hh
    exact (eq_sub_iff_add_eq.mp hh').symm
  map_mul' f g := by
    exact P.integral_mul (parameterFunction κ f) (parameterFunction κ g)
      (parameterFunction_measurable κ hκ _) (parameterFunction_measurable κ hκ _)
      ⟨‖f‖, parameterFunction_norm_le κ _⟩ ⟨‖g‖, parameterFunction_norm_le κ _⟩
      ⟨‖f * g‖, fun t => by simpa only [parameterFunction, Pi.mul_apply, ContinuousMap.mul_apply]
        using parameterFunction_norm_le κ (f * g) t⟩
  commutes' c := by
    change P.integral (fun _ : ℝ => c) _ _ = algebraMap ℂ (E →L[ℂ] E) c
    rw [P.integral_const_eq]
    rfl

theorem parameterCalculus_norm_le (κ : ℝ → X) (hκ : Measurable κ) (P : PVM E) (f : C(X, ℂ)) :
    ‖parameterCalculus κ hκ P f‖ ≤ ‖f‖ := P.norm_integral_le _ _ (parameterFunction_norm_le κ f)

end Parameter

end Proof.Operator
