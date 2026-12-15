module

public import Proof.OperatorPerturbation
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-! Core convergence and the strong resolvent step for arbitrary filters, without separability. -/

@[expose] public section

namespace Proof.Operator

open Filter ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def resolventPlus (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) : E →L[ℂ] E :=
  (2 * Complex.I)⁻¹ • (1 - cayleyTransform A hA)

theorem resolventPlus_apply_plus (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : A.domain) :
    resolventPlus A hA (A x + Complex.I • (x : E)) = (x : E) := by
  simp only [resolventPlus, smul_apply, sub_apply, one_apply_eq_self, cayleyTransform_apply_plus]
  have he : A x + Complex.I • (x : E) - (A x - Complex.I • (x : E)) =
      (2 * Complex.I) • (x : E) := by module
  rw [he, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

theorem resolventPlus_apply_norm_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    ‖resolventPlus A hA x‖ ≤ ‖x‖ := by
  calc
    ‖resolventPlus A hA x‖ = (1 / 2 : ℝ) * ‖x - cayleyTransform A hA x‖ := by
      simp [resolventPlus, norm_smul, norm_inv, norm_mul]
    _ ≤ (1 / 2 : ℝ) * (‖x‖ + ‖cayleyTransform A hA x‖) := by
      gcongr
      exact norm_sub_le _ _
    _ = ‖x‖ := by rw [norm_cayleyTransform]; ring

theorem resolventPlus_norm_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) :
    ‖resolventPlus A hA‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using resolventPlus_apply_norm_le A hA x

/-- Core convergence implies strong convergence of the +i resolvents. The index may be a net. -/
theorem tendsto_resolventPlus_of_core {ι : Type*} (l : Filter ι)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (T : ι → E →ₗ.[ℂ] E) (hT : ∀ i, IsSelfAdjoint (T i))
    (hdom : ∀ i (x : A.domain), (x : E) ∈ (T i).domain)
    (hcore : ∀ x : A.domain, Tendsto (fun i => T i ⟨x, hdom i x⟩) l (nhds (A x))) :
    ∀ y : E, Tendsto (fun i => resolventPlus (T i) (hT i) y) l
      (nhds (resolventPlus A hA y)) := by
  intro y
  obtain ⟨x, rfl⟩ := add_I_surjective_of_isSelfAdjoint A hA y
  rw [resolventPlus_apply_plus]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (i : ι) : resolventPlus (T i) (hT i) (A x + Complex.I • (x : E)) - (x : E) =
      resolventPlus (T i) (hT i) (A x - T i ⟨x, hdom i x⟩) := by
    have hi := resolventPlus_apply_plus (T i) (hT i) ⟨x, hdom i x⟩
    calc
      _ = resolventPlus (T i) (hT i) (A x + Complex.I • (x : E)) -
          resolventPlus (T i) (hT i) (T i ⟨x, hdom i x⟩ + Complex.I • (x : E)) := by rw [hi]
      _ = _ := by rw [← map_sub]; congr 1; abel
  simp_rw [he]
  apply squeeze_zero (fun i => norm_nonneg _)
    (fun i => resolventPlus_apply_norm_le (T i) (hT i) _)
  simpa only [sub_self, norm_zero] using
    ((tendsto_const_nhds : Tendsto (fun _ : ι => A x) l (nhds (A x))).sub (hcore x)).norm

/-- Products converge strongly when the left family has a common operator norm bound. -/
theorem tendsto_strong_mul {ι : Type*} (l : Filter ι)
    (S T : ι → E →L[ℂ] E) (S₀ T₀ : E →L[ℂ] E) (C : ℝ)
    (hC : 0 ≤ C) (hbound : ∀ i, ‖S i‖ ≤ C)
    (hS : ∀ x, Tendsto (fun i => S i x) l (nhds (S₀ x)))
    (hT : ∀ x, Tendsto (fun i => T i x) l (nhds (T₀ x))) :
    ∀ x, Tendsto (fun i => (S i * T i) x) l (nhds ((S₀ * T₀) x)) := by
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb (i : ι) : ‖(S i * T i) x - (S₀ * T₀) x‖ ≤
      C * ‖T i x - T₀ x‖ + ‖S i (T₀ x) - S₀ (T₀ x)‖ := by
    calc
      _ = ‖S i (T i x - T₀ x) + (S i (T₀ x) - S₀ (T₀ x))‖ := by
        simp only [mul_apply_eq_comp, map_sub]
        congr 1
        abel
      _ ≤ ‖S i (T i x - T₀ x)‖ + ‖S i (T₀ x) - S₀ (T₀ x)‖ := norm_add_le _ _
      _ ≤ C * ‖T i x - T₀ x‖ + ‖S i (T₀ x) - S₀ (T₀ x)‖ := by
        gcongr
        exact ((S i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hbound i) (norm_nonneg _))
  apply squeeze_zero (fun i => norm_nonneg _) hb
  have hleft := (hT x).sub_const (T₀ x) |>.norm
  have hright := (hS (T₀ x)).sub_const (S₀ (T₀ x)) |>.norm
  simpa using (tendsto_const_nhds.mul hleft).add hright

end Proof.Operator
