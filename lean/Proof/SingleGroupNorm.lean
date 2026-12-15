module

public import Proof.ProjectionGap
public import Proof.SpectralBounds
public import Proof.SpectralGram
public import Proof.GroupParameters
import Mathlib.Tactic

set_option linter.style.header false

/-! The norm-attaining group-vector argument proving the second assertion in (single). -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

theorem matrix_norm_attains_unit [Nontrivial (EuclideanSpace ℂ (Fin n))]
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ z : EuclideanSpace ℂ (Fin n), ‖z‖ = 1 ∧ ‖toEuclideanLin M z‖ = ‖M‖ := by
  let T := toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M
  have hs : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨z, hz, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ (Fin n)) 1).exists_isMaxOn
    hs T.continuous.norm.continuousOn
  have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hop : ‖T‖ ≤ ‖T z‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
    intro x hx
    exact hmax (by simpa [Metric.mem_sphere, dist_zero_right] using hx)
  have hle : ‖T z‖ ≤ ‖T‖ := by simpa [hz1] using T.le_opNorm z
  exact ⟨z, hz1, le_antisymm hle hop⟩

theorem centered_projection_perturbation (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) (c : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    centeredApply A c (toEuclideanLin (spectralProjection A hA S) z) =
      toEuclideanLin (spectralProjection A hA S) (centeredApply (A + V) c z) -
        toEuclideanLin (spectralProjection A hA S) (toEuclideanLin V z) := by
  simp only [centeredApply]
  rw [map_sub, map_smul, map_add, LinearMap.add_apply, map_add,
    spectralProjection_commutes_apply]
  module

/-- The paper's uniform lower bound on the old complementary component of a group vector. -/
theorem single_group_complement_norm (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ) (g : GroupParameters) (c : ℝ)
    (hgap : ∀ s ∈ S, g.H ≤ |s - c|)
    (hoff : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4) (w : EuclideanSpace ℂ (Fin n))
    (hw : toEuclideanLin (spectralProjection (A + V) (hA.add hV)
      {t | |t - c| < g.a}) w = w) :
    (1 / 2 : ℝ) * ‖w‖ ≤ ‖w - toEuclideanLin (spectralProjection A hA S) w‖ := by
  classical
  rcases subsingleton_or_nontrivial (EuclideanSpace ℂ (Fin n)) with hsub | hnontriv
  · have hw0 : w = 0 := Subsingleton.elim _ _
    simp [hw0]
  let P := spectralProjection A hA S
  let Q := spectralProjection (A + V) (hA.add hV) {t | |t - c| < g.a}
  let p := toEuclideanLin P
  let q := toEuclideanLin Q
  let M := P * Q
  let qop := ‖M‖
  have hM (x : EuclideanSpace ℂ (Fin n)) : toEuclideanLin M x = p (q x) := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (P * Q) x = _
    rw [map_mul]
    rfl
  have hbound (x : EuclideanSpace ℂ (Fin n)) (hx : q x = x) : ‖p x‖ ≤ qop * ‖x‖ := by
    have h := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM] at h
    change ‖toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ at h
    rw [hM, hx] at h
    exact h
  by_cases hzero : qop = 0
  · have hpw : p w = 0 := by
      have h := hbound w hw
      rw [hzero, zero_mul] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    change (1 / 2 : ℝ) * ‖w‖ ≤ ‖w - p w‖
    rw [hpw, sub_zero]
    nlinarith [norm_nonneg w]
  have hqop : 0 < qop := lt_of_le_of_ne (norm_nonneg M) (Ne.symm hzero)
  obtain ⟨z, hz1, hmax⟩ := matrix_norm_attains_unit M
  have hmax' : ‖p (q z)‖ = qop := by simpa only [hM] using hmax
  have hqidem : q (q z) = q z := spectralProjection_idem _ _ _ z
  have hqle : ‖q z‖ ≤ 1 := by
    simpa only [hz1] using spectralProjection_apply_norm_le (A + V) (hA.add hV) _ z
  have hqge : 1 ≤ ‖q z‖ := by
    have h := hbound (q z) hqidem
    rw [hmax'] at h
    nlinarith
  have hqnorm : ‖q z‖ = 1 := le_antisymm hqle hqge
  have hqz : q z = z := by
    have h := spectralProjection_pythagoras (A + V) (hA.add hV) {t | |t - c| < g.a} z
    change ‖z‖ ^ 2 = ‖q z‖ ^ 2 + ‖z - q z‖ ^ 2 at h
    rw [hz1, hqnorm] at h
    have hnorm0 : ‖z - q z‖ = 0 := by nlinarith [norm_nonneg (z - q z)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hpz : ‖p z‖ = qop := by simpa only [hqz] using hmax'
  have hBbound : ‖centeredApply (A + V) c z‖ ≤ g.a := by
    have h := centeredApply_norm_le (A + V) (hA.add hV) c g.a g.a_pos.le z (by
      intro j hj
      have hm : (hA.add hV).eigenvalues j ∈ {t | |t - c| < g.a} := by
        by_contra h
        exact hj (spectralProjection_support _ _ _ z hqz j h)
      exact hm.le)
    simpa only [hz1, mul_one] using h
  have hBsupport : q (centeredApply (A + V) c z) = centeredApply (A + V) c z := by
    dsimp [q, Q]
    rw [centeredApply, map_sub, map_smul, spectralProjection_commutes_apply, hqz]
  have hpB : ‖p (centeredApply (A + V) c z)‖ ≤ qop * g.a :=
    (hbound _ hBsupport).trans (mul_le_mul_of_nonneg_left hBbound hqop.le)
  have hpVz : ‖p (toEuclideanLin V z)‖ ≤ ‖V‖ * ‖z - p z‖ := by
    rw [spectralProjection_offDiagonal_apply A V hA S hoff]
    have h := spectralProjection_apply_norm_le A hA S (toEuclideanLin V (z - p z))
    have hv := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) V).le_opNorm (z - p z)
    rw [l2_opNorm_toEuclideanCLM] at hv
    exact h.trans hv
  have hAlo : g.H * qop ≤ ‖centeredApply A c (p z)‖ := by
    rw [← hpz]
    apply le_centeredApply_norm A hA c g.H g.H_pos.le
    intro j hj
    apply hgap
    by_contra h
    exact hj (spectralProjection_support A hA S (p z) (spectralProjection_idem A hA S z) j h)
  have hcenter := centered_projection_perturbation A V hA S c z
  have hAup : ‖centeredApply A c (p z)‖ ≤ qop * g.a + ‖V‖ * ‖z - p z‖ := by
    rw [hcenter]
    exact (norm_sub_le _ _).trans (add_le_add hpB hpVz)
  have hsplit := spectralProjection_pythagoras A hA S z
  change ‖z‖ ^ 2 = ‖p z‖ ^ 2 + ‖z - p z‖ ^ 2 at hsplit
  rw [hz1, hpz] at hsplit
  have hang : qop ^ 2 ≤ 3 / 4 := by
    have hhalf : (1 / 2 : ℝ) * qop ≤ ‖V‖ * ‖z - p z‖ := by
      have h := mul_le_mul_of_nonneg_right g.H_sub_a_ge_half hqop.le
      nlinarith
    have hsq := pow_le_pow_left₀ (show 0 ≤ (1 / 2 : ℝ) * qop by positivity) hhalf 2
    have hmul := mul_le_mul_of_nonneg_right hnorm (sq_nonneg ‖z - p z‖)
    rw [mul_pow, mul_pow] at hsq
    nlinarith
  have hpw := hbound w hw
  have hpwsq := pow_le_pow_left₀ (norm_nonneg _) hpw 2
  rw [mul_pow] at hpwsq
  have hmul := mul_le_mul_of_nonneg_right hang (sq_nonneg ‖w‖)
  have hwP := spectralProjection_pythagoras A hA S w
  change (1 / 2 : ℝ) * ‖w‖ ≤ ‖w - p w‖
  nlinarith [norm_nonneg (w - p w), norm_nonneg w]

end Proof
