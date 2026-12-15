module
/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
-- Port extension, 2026-12-14: reusable orbit calculus from the upstream uniqueness proof.

public import Spectral.Spectral.Uniqueness

/-! # Strong unitary orbit calculus and relative orbits on the common generator domain -/

@[expose] public section

open Filter MeasureTheory

namespace StrongContUnitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem norm_apply_aux (U : StrongContUnitary E) (t : ℝ) (x : E) :
    ‖U.toFun t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (U.isUnitary t) x

theorem map_mem_generator_domain (U : StrongContUnitary E)
    (s : ℝ) (x : U.generator.domain) :
    U.toFun s (x : E) ∈ U.generator.domain := by
  rw [U.mem_generator_domain_iff]
  refine ⟨U.toFun s (U.generator x), ?_⟩
  convert Tendsto.comp (U.toFun s).continuous.continuousAt
    (U.tendsto_generator x) using 1
  funext t
  change (Complex.I * (t : ℂ))⁻¹ •
      (U.toFun t (U.toFun s (x : E)) - U.toFun s (x : E)) =
    U.toFun s ((Complex.I * (t : ℂ))⁻¹ • (U.toFun t (x : E) - x))
  rw [map_smul, map_sub]
  congr 1
  rw [← mul_apply_eq_comp, ← U.add]
  rw [add_comm, U.add, mul_apply_eq_comp]

theorem hasDerivAt_apply (U : StrongContUnitary E)
    (x : U.generator.domain) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ U.toFun t (x : E))
      (Complex.I • U.toFun s (U.generator x)) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hscaled := (U.tendsto_generator x).const_smul Complex.I
  have hmapped := Tendsto.comp (U.toFun s).continuous.continuousAt hscaled
  convert hmapped using 1
  · funext t
    change (t⁻¹ : ℝ) • (U.toFun (s + t) (x : E) - U.toFun s (x : E)) =
      U.toFun s (Complex.I • ((Complex.I * (t : ℂ))⁻¹ •
        (U.toFun t (x : E) - (x : E))))
    rw [U.add, mul_apply_eq_comp]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rw [← map_sub, ← map_smul]
    congr 1
    rw [smul_smul]
    congr 1
    rw [mul_inv_rev, Complex.inv_I]
    ring_nf
    rw [Complex.I_sq]
    rw [neg_mul, one_mul, neg_neg]
    change ((t⁻¹ : ℝ) : ℂ) = ((t : ℝ) : ℂ)⁻¹
    exact Complex.ofReal_inv t
  · rw [map_smul]

theorem tendsto_apply
    (U : StrongContUnitary E) {α : Type*} {l : Filter α}
    {t : α → ℝ} {t₀ : ℝ} {y : α → E} {y₀ : E}
    (ht : Tendsto t l (nhds t₀)) (hy : Tendsto y l (nhds y₀)) :
    Tendsto (fun a => U.toFun (t a) (y a)) l (nhds (U.toFun t₀ y₀)) := by
  have hzero : Tendsto (fun a => U.toFun (t a) (y a - y₀)) l (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, sub_self, norm_apply_aux, norm_zero] using
      (hy.sub (tendsto_const_nhds :
        Tendsto (fun _ : α => y₀) l (nhds y₀))).norm
  have hfixed : Tendsto (fun a => U.toFun (t a) y₀) l
      (nhds (U.toFun t₀ y₀)) :=
    (U.stronglyContinuous y₀).continuousAt.tendsto.comp ht
  convert hzero.add hfixed using 1
  · funext a
    rw [map_sub, sub_add_cancel]
  · rw [zero_add]

private theorem relative_hasDerivAt_zero
    (U V : StrongContUnitary E) (y : E)
    (hUy : y ∈ U.generator.domain) (hVy : y ∈ V.generator.domain) :
    HasDerivAt (fun h : ℝ => U.toFun (-h) (V.toFun h y))
      (Complex.I • (V.generator ⟨y, hVy⟩ - U.generator ⟨y, hUy⟩)) 0 := by
  let yu : U.generator.domain := ⟨y, hUy⟩
  let yv : V.generator.domain := ⟨y, hVy⟩
  have hVslope : Tendsto
      (fun h : ℝ => h⁻¹ • (V.toFun h y - y))
      (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I • V.generator yv)) := by
    simpa only [zero_add, V.zero, one_apply_eq_self] using
      (hasDerivAt_apply V yv 0).tendsto_slope_zero
  have hUneg := (hasDerivAt_apply U yu 0).scomp_of_eq
    (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp only [neg_zero])
  have hUslope : Tendsto
      (fun h : ℝ => h⁻¹ • (U.toFun (-h) y - y))
      (nhdsWithin 0 {0}ᶜ) (nhds (-Complex.I • U.generator yu)) := by
    convert hUneg.tendsto_slope_zero using 1
    · funext h
      dsimp only [yu, Function.comp_apply]
      rw [zero_add, neg_zero, U.zero, one_apply_eq_self]
    · congr 1
      rw [U.zero, one_apply_eq_self]
      module
  have htneg : Tendsto (fun h : ℝ => -h)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hle : nhdsWithin (0 : ℝ) {0}ᶜ ≤ nhds 0 := inf_le_left
    simpa only [neg_zero] using
      ((continuous_neg : Continuous fun h : ℝ => -h).tendsto 0).mono_left hle
  have hfirst : Tendsto
      (fun h : ℝ => U.toFun (-h) (h⁻¹ • (V.toFun h y - y)))
      (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I • V.generator yv)) := by
    simpa only [U.zero, one_apply_eq_self] using
      tendsto_apply U htneg hVslope
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hsum := hfirst.add hUslope
  convert hsum using 1
  · funext h
    simp only [zero_add, neg_zero, U.zero, V.zero, one_apply_eq_self]
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rw [map_smul, map_sub]
    module
  · congr 1
    module

/-- On the common domain, the derivative of a relative orbit is the bounded generator difference.
The proof uses strong convergence of unitaries. -/
theorem relative_hasDerivAt_on_domain
    (U T : StrongContUnitary E) (W : E →L[ℂ] E)
    (hdom : U.generator.domain = T.generator.domain)
    (hdiff : ∀ (y : E) (hU : y ∈ U.generator.domain) (hT : y ∈ T.generator.domain),
      T.generator ⟨y, hT⟩ - U.generator ⟨y, hU⟩ = W y)
    (x : U.generator.domain) (s : ℝ) :
    HasDerivAt (fun t : ℝ => U.toFun (-t) (T.toFun t (x : E)))
      (Complex.I • U.toFun (-s) (W (T.toFun s (x : E)))) s := by
  have hxT : (x : E) ∈ T.generator.domain := by
    rw [← hdom]
    exact x.property
  let xt : T.generator.domain := ⟨(x : E), hxT⟩
  let y : E := T.toFun s (x : E)
  have hyT : y ∈ T.generator.domain := T.map_mem_generator_domain s xt
  have hyU : y ∈ U.generator.domain := by
    rw [hdom]
    exact hyT
  have hrel := relative_hasDerivAt_zero U T y hyU hyT
  rw [hdiff] at hrel
  have hmapped : HasDerivAt
      (fun h : ℝ => U.toFun (-s) (U.toFun (-h) (T.toFun h y)))
      (Complex.I • U.toFun (-s) (W y)) 0 := by
    have hconst := hasDerivAt_const (x := (0 : ℝ))
      (c := (U.toFun (-s)).restrictScalars ℝ)
    simpa only [ContinuousLinearMap.coe_restrictScalars', zero_apply, zero_add,
      map_zero, map_smul] using hconst.clm_apply hrel
  have hshift := hmapped.scomp_of_eq s ((hasDerivAt_id s).sub_const s)
    (by simp only [id_eq, sub_self])
  convert hshift using 1
  · funext t
    simp only [Function.comp_apply, id_eq]
    dsimp only [y]
    symm
    calc
      U.toFun (-s) (U.toFun (-(t - s))
          (T.toFun (t - s) (T.toFun s (x : E)))) =
          (U.toFun (-s) * U.toFun (-(t - s)))
            ((T.toFun (t - s) * T.toFun s) (x : E)) := by
        rw [mul_apply_eq_comp, mul_apply_eq_comp]
      _ = U.toFun (-s + -(t - s)) (T.toFun ((t - s) + s) (x : E)) := by
        rw [← U.add, ← T.add]
      _ = U.toFun (-t) (T.toFun t (x : E)) := by
        congr 2 <;> ring_nf
  · simp only [one_smul]
    rfl

end StrongContUnitary
