module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic

set_option linter.style.header false

/-! The normal equation at a norm-attaining vector, used for (sing). -/

@[expose] public section

namespace Proof

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem norm_attainer_normal_equation (T : E →L[ℂ] F) (z : E)
    (hz : ‖z‖ = 1) (hTz : ‖T z‖ = ‖T‖) :
    (T.adjoint.comp T) z = ((‖T‖ ^ 2 : ℝ) : ℂ) • z := by
  let R := T.adjoint.comp T
  have hR : IsSelfAdjoint R := by
    change R.adjoint = R
    simp [R, adjoint_comp]
  have heq (x : E) : R.reApplyInnerSelf x = ‖T x‖ ^ 2 := by
    exact (T.apply_norm_sq_eq_inner_adjoint_left x).symm
  have hm : IsMaxOn R.reApplyInnerSelf (Metric.sphere (0 : E) ‖z‖) z := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right, hz] using hx
    change R.reApplyInnerSelf x ≤ R.reApplyInnerSelf z
    rw [heq, heq, hTz]
    have hb := T.le_opNorm x
    rw [hx1, mul_one] at hb
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hs := hR.eq_smul_self_of_isLocalExtrOn (Or.inr hm.isLocalMaxOn)
  simpa [ContinuousLinearMap.rayleighQuotient, heq, hz, hTz, R] using hs

end Proof
