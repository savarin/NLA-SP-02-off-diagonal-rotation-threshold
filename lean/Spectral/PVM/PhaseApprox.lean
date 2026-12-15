module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: finite spectral phases with representatives in a given set.

public import Spectral.PVM.Convergence
public import Spectral.Stone.Theorem

/-! # Finite spectral phase approximations preserving the spectral set

`SimpleFunc.approxOn` supplies finite nearest-point partitions with values in `S`.
Convergence on `S` and the unit modulus of every phase give strong bounded convergence.
-/

@[expose] public section

open Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A finite spectral sum whose every representative lies in `S`. -/
noncomputable def PVM.phaseApprox (P : PVM E) (S : Set ℝ) (s₀ : ℝ) (hs₀ : s₀ ∈ S)
    (a t : ℝ) (n : ℕ) : E →L[ℂ] E :=
  P.simpleIntegral ((SimpleFunc.approxOn id measurable_id S s₀ hs₀ n).map
    (fun r => Complex.exp (↑t * ↑(r / a) * Complex.I)))

theorem PVM.norm_phaseApprox_le (P : PVM E) (S : Set ℝ) (s₀ : ℝ) (hs₀ : s₀ ∈ S)
    (a t : ℝ) (n : ℕ) : ‖P.phaseApprox S s₀ hs₀ a t n‖ ≤ 1 := by
  apply P.norm_simpleIntegral_le
  intro r
  rw [SimpleFunc.map_apply,
    show (↑t * ↑((SimpleFunc.approxOn id measurable_id S s₀ hs₀ n r) / a) *
      Complex.I : ℂ) = ↑(t * ((SimpleFunc.approxOn id measurable_id S s₀ hs₀ n r) / a)) *
        Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- The approximations converge on any vector belonging to the spectral subspace of `S`. -/
theorem PVM.tendsto_phaseApprox (P : PVM E) (S : Set ℝ) (hS : MeasurableSet S)
    (s₀ : ℝ) (hs₀ : s₀ ∈ S) (a t : ℝ) (x : E) (hx : P.proj S x = x) :
    Tendsto (fun n => P.phaseApprox S s₀ hs₀ a t n x) atTop
      (nhds (P.phaseUnitaryGroup.toFun (t / a) x)) := by
  let q (n : ℕ) := SimpleFunc.approxOn id measurable_id S s₀ hs₀ n
  let phase : ℝ → ℂ := fun r => Complex.exp (↑t * ↑(r / a) * Complex.I)
  let F (n : ℕ) := (q n).map phase
  have hphase : Continuous phase := by dsimp only [phase]; fun_prop
  have hnorm (r : ℝ) : ‖phase r‖ = 1 := by
    dsimp only [phase]
    rw [show (↑t * ↑(r / a) * Complex.I : ℂ) = ↑(t * (r / a)) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hFnorm (n : ℕ) (r : ℝ) : ‖F n r‖ ≤ 1 := by
    change ‖phase (q n r)‖ ≤ 1
    exact (hnorm _).le
  have hae : ∀ᵐ r ∂P.scalarMeasure x, r ∈ S := by
    have hμ := P.scalarMeasure_proj x S hS
    rw [hx] at hμ
    rw [hμ]
    exact ae_restrict_mem hS
  have hlim : ∀ᵐ r ∂P.scalarMeasure x,
      Tendsto (fun n => F n r) atTop (nhds (phase r)) := by
    filter_upwards [hae] with r hr
    exact hphase.continuousAt.tendsto.comp
      (SimpleFunc.tendsto_approxOn measurable_id hs₀ (subset_closure hr))
  have h := P.tendsto_integral_of_ae_tendsto (fun n => F n) phase
    (fun n => (F n).measurable) hphase.measurable 1 zero_le_one hFnorm
    (fun r => (hnorm r).le) x hlim
  simp_rw [P.integral_simpleFunc] at h
  have heq : phase = stonePhase (t / a) := by
    funext r
    dsimp only [phase, stonePhase]
    congr 1
    push_cast
    ring
  have hop : P.integral phase hphase.measurable ⟨1, fun r => (hnorm r).le⟩ =
      P.phaseUnitaryGroup.toFun (t / a) := by
    change P.integral phase hphase.measurable ⟨1, fun r => (hnorm r).le⟩ =
      P.integral (stonePhase (t / a)) (stonePhase_measurable (t / a))
        ⟨1, stonePhase_bounded (t / a)⟩
    congr 1
  change Tendsto (fun n => P.simpleIntegral (F n) x) atTop
    (nhds (P.phaseUnitaryGroup.toFun (t / a) x))
  rw [← hop]
  exact h
