module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: bounded convergence in the strong operator topology.

public import Spectral.PVM.Unbounded

/-! # Strong bounded convergence for spectral integrals -/

@[expose] public section

open Filter MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- On a bounded simple function the two spectral integral constructions agree. -/
theorem PVM.integral_simpleFunc (P : PVM E) (f : SimpleFunc ℝ ℂ)
    (hbdd : ∃ C, ∀ r, ‖f r‖ ≤ C) :
    P.integral f f.measurable hbdd = P.simpleIntegral f := by
  have hU : TendstoUniformly (fun _n : ℕ => fun r => f r) f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    exact Eventually.of_forall (fun _ r => by rw [dist_self]; exact hε)
  exact tendsto_nhds_unique
    (P.tendsto_simpleIntegral_of_tendstoUniformly f f.measurable hbdd (fun _ => f) hU)
    tendsto_const_nhds

theorem PVM.integral_const_eq (P : PVM E) (c : ℂ) :
    P.integral (fun _ : ℝ => c) measurable_const ⟨‖c‖, fun _ => le_rfl⟩ = c • 1 := by
  calc
    P.integral (fun _ : ℝ => c) measurable_const ⟨‖c‖, fun _ => le_rfl⟩ =
        P.simpleIntegral (SimpleFunc.const ℝ c) :=
      P.integral_simpleFunc (SimpleFunc.const ℝ c) ⟨‖c‖, fun _ => le_rfl⟩
    _ = c • 1 := P.simpleIntegral_const c

theorem PVM.integral_const_mul (P : PVM E) (c : ℂ) (f : ℝ → ℂ) (hf : Measurable f)
    (hbdd : ∃ C, ∀ r, ‖f r‖ ≤ C) (hbddMul : ∃ C, ∀ r, ‖c * f r‖ ≤ C) :
    P.integral (fun r => c * f r) (measurable_const.mul hf) hbddMul =
      c • P.integral f hf hbdd := by
  change P.integral ((fun _ : ℝ => c) * f) (measurable_const.mul hf) hbddMul = _
  rw [P.integral_mul (fun _ : ℝ => c) f measurable_const hf ⟨‖c‖, fun _ => le_rfl⟩
    hbdd hbddMul, P.integral_const_eq, smul_mul_assoc, one_mul]

/-- Equality almost everywhere for the scalar measure of a vector suffices for equality on it. -/
theorem PVM.integral_apply_congr_ae (P : PVM E) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (hbddf : ∃ C, ∀ r, ‖f r‖ ≤ C) (hbddg : ∃ C, ∀ r, ‖g r‖ ≤ C)
    (x : E) (hfg : f =ᵐ[P.scalarMeasure x] g) :
    P.integral f hf hbddf x = P.integral g hg hbddg x := by
  obtain ⟨C, hC⟩ := hbddf
  obtain ⟨D, hD⟩ := hbddg
  have hdiff : ∃ M, ∀ r, ‖(f - g) r‖ ≤ M :=
    ⟨C + D, fun r => (norm_sub_le _ _).trans (add_le_add (hC r) (hD r))⟩
  have hid := P.ofReal_norm_sq_integral (f - g) (hf.sub hg) hdiff x
  rw [P.integral_sub f g hf hg ⟨C, hC⟩ ⟨D, hD⟩ hdiff] at hid
  have hzero : (∫⁻ r, ‖(f - g) r‖₊ ^ 2 ∂P.scalarMeasure x) = 0 := by
    have hae : (fun r => (‖(f - g) r‖₊ ^ 2 : ENNReal)) =ᵐ[P.scalarMeasure x] (fun _ => 0) := by
      filter_upwards [hfg] with r hr
      simp [Pi.sub_apply, hr]
    simpa only [lintegral_zero] using lintegral_congr_ae hae
  rw [hzero] at hid
  have hsq := ENNReal.ofReal_eq_zero.mp hid
  have hnorm : ‖P.integral f hf ⟨C, hC⟩ x - P.integral g hg ⟨D, hD⟩ x‖ = 0 := by
    change ‖P.integral f hf ⟨C, hC⟩ x - P.integral g hg ⟨D, hD⟩ x‖ ^ 2 ≤ 0 at hsq
    nlinarith [norm_nonneg (P.integral f hf ⟨C, hC⟩ x - P.integral g hg ⟨D, hD⟩ x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Uniformly bounded measurable multipliers converging almost everywhere for a vector's
scalar measure give convergence of their spectral integrals on that vector. -/
theorem PVM.tendsto_integral_of_ae_tendsto (P : PVM E)
    (F : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hFC : ∀ n r, ‖F n r‖ ≤ C) (hfC : ∀ r, ‖f r‖ ≤ C)
    (x : E) (hlim : ∀ᵐ r ∂P.scalarMeasure x, Tendsto (fun n => F n r) atTop (nhds (f r))) :
    Tendsto (fun n => P.integral (F n) (hF n) ⟨C, hFC n⟩ x) atTop
      (nhds (P.integral f hf ⟨C, hfC⟩ x)) := by
  have hdiff (n : ℕ) (r : ℝ) : ‖F n r - f r‖ ≤ 2 * C := by
    calc
      ‖F n r - f r‖ ≤ ‖F n r‖ + ‖f r‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith [hFC n r, hfC r]
  let hbdd (n : ℕ) : ∃ D, ∀ r, ‖(F n - f) r‖ ≤ D := ⟨2 * C, hdiff n⟩
  have hL2 : Tendsto
      (fun n => ∫⁻ r, (↑(‖F n r - f r‖₊ ^ 2) : ENNReal) ∂P.scalarMeasure x)
      atTop (nhds 0) := by
    have h := tendsto_lintegral_of_dominated_convergence
      (μ := P.scalarMeasure x)
      (F := fun n r => (↑(‖F n r - f r‖₊ ^ 2) : ENNReal)) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal ((2 * C) ^ 2))
      (fun n => (((hF n).sub hf).nnNorm.pow_const 2).coe_nnreal_ennreal) ?_ ?_ ?_
    · simpa only [lintegral_zero] using h
    · intro n
      apply Eventually.of_forall
      intro r
      calc
        (↑(‖F n r - f r‖₊ ^ 2) : ENNReal) =
            ENNReal.ofReal (‖F n r - f r‖ ^ 2) := by
          rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
            eNorm_eq_nnNorm, ENNReal.coe_pow]
        _ ≤ ENNReal.ofReal ((2 * C) ^ 2) := ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (hdiff n r))
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.scalarMeasure_lt_top x Set.univ).ne
    · filter_upwards [hlim] with r hr
      have hzero : Tendsto (fun n => F n r - f r) atTop (nhds 0) := by
        simpa only [sub_self] using hr.sub (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => f r) atTop (nhds (f r)))
      have hsq : Tendsto (fun n => ENNReal.ofReal (‖F n r - f r‖ ^ 2)) atTop (nhds 0) := by
        simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal (hzero.norm.pow 2)
      convert hsq using 1
      funext n
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm,
        eNorm_eq_nnNorm, ENNReal.coe_pow]
  have hnorm : Tendsto
      (fun n => ENNReal.ofReal
        (‖P.integral (F n) (hF n) ⟨C, hFC n⟩ x - P.integral f hf ⟨C, hfC⟩ x‖ ^ 2))
      atTop (nhds 0) := by
    convert hL2 using 1
    funext n
    have hid := P.ofReal_norm_sq_integral (F n - f) ((hF n).sub hf) (hbdd n) x
    rw [P.integral_sub (F n) f (hF n) hf ⟨C, hFC n⟩ ⟨C, hfC⟩ (hbdd n)] at hid
    simpa only [Pi.sub_apply, sub_apply, ENNReal.coe_pow] using hid
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hnorm
  have hsq : Tendsto
      (fun n => ‖P.integral (F n) (hF n) ⟨C, hFC n⟩ x - P.integral f hf ⟨C, hfC⟩ x‖ ^ 2)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_zero] using hreal
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
