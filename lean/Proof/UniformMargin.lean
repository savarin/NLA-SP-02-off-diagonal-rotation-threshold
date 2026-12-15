module

public import Proof.SpectralTailMoments
import Mathlib.Tactic

set_option linter.style.header false

/-! The dimension-independent positive-margin argument in (absolute), from the moment estimates. -/

@[expose] public section

namespace Proof

open scoped Classical

variable {I : Type*} [Fintype I]

theorem restricted_familyNorm_sq (p : I → Prop) (x : I → ℂ) :
    familyNorm (fun i => if p i then x i else 0) ^ 2 =
      ∑ i ∈ Finset.univ.filter p, ‖x i‖ ^ 2 := by
  rw [familyNorm_sq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i <;> simp [h]

/-- The paper's final contradiction, keeping the quantitative inputs explicit.
This is an assembly lemma, not an added hypothesis in the public uniform statement. -/
theorem uniform_margin_from_moments (d τ : I → ℝ) (ξ y : I → ℂ)
    (hτ : ∀ i, 0 ≤ τ i) (hτd : ∀ i, τ i ≤ d i)
    (M η D Zbound Ybound ρ : ℝ) (hM : 0 < M) (hη : 0 < η) (hD : 0 < D)
    (hZbound : 0 ≤ Zbound) (hYbound : 0 ≤ Ybound) (hDsq : D ^ 2 = Zbound * Ybound)
    (hρ : 0 ≤ ρ) (hmass : (∑ i, ‖y i‖ ^ 2) ≤ ρ ^ 2)
    (hZ : 1 / 12 ≤ ∑ i, τ i * ‖ξ i‖ ^ 2)
    (hZu : (∑ i, τ i * ‖ξ i‖ ^ 2) ≤ Zbound)
    (hYu : (∑ i, τ i * ‖y i‖ ^ 2) ≤ Ybound * ρ ^ 2)
    (hfar : (∑ i ∈ Finset.univ.filter (fun i => M < d i), τ i * ‖ξ i‖ ^ 2) ≤ 1 / 24)
    (hpenalty : η * (∑ i ∈ Finset.univ.filter (fun i => d i ≤ M), ‖y i - ξ i‖ ^ 2) ≤
      2 * Real.sqrt ((∑ i, τ i * ‖ξ i‖ ^ 2) * (∑ i, τ i * ‖y i‖ ^ 2))) :
    min (1 / (2 * Real.sqrt (24 * M))) (η / (192 * M * D)) ≤ ρ := by
  let Z := ∑ i, τ i * ‖ξ i‖ ^ 2
  let Y := ∑ i, τ i * ‖y i‖ ^ 2
  let near := Finset.univ.filter (fun i => d i ≤ M)
  let far := Finset.univ.filter (fun i => M < d i)
  let xn := fun i => if d i ≤ M then ξ i else 0
  let yn := fun i => if d i ≤ M then y i else 0
  let c := 1 / (2 * Real.sqrt (24 * M))
  have hsqrt : 0 < Real.sqrt (24 * M) := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcsq : c ^ 2 = 1 / (96 * M) := by
    dsimp [c]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsplit : Z = (∑ i ∈ near, τ i * ‖ξ i‖ ^ 2) + ∑ i ∈ far, τ i * ‖ξ i‖ ^ 2 := by
    dsimp [Z, near, far]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hd : d i ≤ M
    · simp [hd, not_lt.mpr hd]
    · simp [hd, lt_of_not_ge hd]
  have hnear : 1 / 24 ≤ ∑ i ∈ near, τ i * ‖ξ i‖ ^ 2 := by
    change 1 / 12 ≤ Z at hZ
    linarith
  have hnearMass : 1 / (24 * M) ≤ ∑ i ∈ near, ‖ξ i‖ ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 24 * M)).mpr
    have hb : (∑ i ∈ near, τ i * ‖ξ i‖ ^ 2) ≤ M * ∑ i ∈ near, ‖ξ i‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hd := (Finset.mem_filter.mp hi).2
      exact mul_le_mul_of_nonneg_right ((hτd i).trans hd) (sq_nonneg _)
    nlinarith
  have hxn : 4 * c ^ 2 ≤ familyNorm xn ^ 2 := by
    dsimp only [xn]
    rw [restricted_familyNorm_sq]
    dsimp only [near] at hnearMass
    rw [hcsq]
    convert hnearMass using 1 <;> ring
  have hyn : familyNorm yn ≤ ρ := by
    apply (sq_le_sq₀ (familyNorm_nonneg _) hρ).mp
    dsimp only [yn]
    rw [restricted_familyNorm_sq]
    apply le_trans _ hmass
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => sq_nonneg _)
  have htriangle : familyNorm xn ≤ familyNorm (fun i => yn i - xn i) + familyNorm yn := by
    have hh := familyNorm_add (fun i => xn i - yn i) yn
    have he : (fun i => (xn i - yn i) + yn i) = xn := by funext i; abel
    rw [he] at hh
    have hneg : familyNorm (fun i => xn i - yn i) = familyNorm (fun i => yn i - xn i) := by
      apply (sq_eq_sq₀ (familyNorm_nonneg _) (familyNorm_nonneg _)).mp
      simp only [familyNorm_sq, norm_sub_rev]
    rwa [hneg] at hh
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun i _ => mul_nonneg (hτ i) (sq_nonneg _)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun i _ => mul_nonneg (hτ i) (sq_nonneg _)
  have hroot : Real.sqrt (Z * Y) ≤ D * ρ := by
    have hb : Z * Y ≤ (D * ρ) ^ 2 := by
      calc
        Z * Y ≤ Zbound * (Ybound * ρ ^ 2) := mul_le_mul hZu hYu hY0 hZbound
        _ = (D * ρ) ^ 2 := by rw [mul_pow, hDsq]; ring
    apply (Real.sqrt_le_iff).mpr
    exact ⟨mul_nonneg hD.le hρ, hb⟩
  by_cases hlarge : c ≤ ρ
  · exact (min_le_left _ _).trans hlarge
  have hsmall : ρ < c := lt_of_not_ge hlarge
  have hdiff : c ^ 2 ≤ familyNorm (fun i => yn i - xn i) ^ 2 := by
    have hn := familyNorm_nonneg xn
    have hnd := familyNorm_nonneg (fun i => yn i - xn i)
    have hlin : 2 * c ≤ familyNorm xn := by
      apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * c) hn).mp
      nlinarith [hxn]
    have hlin2 : c ≤ familyNorm (fun i => yn i - xn i) := by linarith
    exact pow_le_pow_left₀ hc.le hlin2 2
  have heDiff : familyNorm (fun i => yn i - xn i) ^ 2 =
      ∑ i ∈ near, ‖y i - ξ i‖ ^ 2 := by
    have he : (fun i => yn i - xn i) = (fun i => if d i ≤ M then y i - ξ i else 0) := by
      funext i
      dsimp [xn, yn]
      split_ifs <;> simp
    rw [he, restricted_familyNorm_sq]
  have hbudget : η / (96 * M) ≤ 2 * D * ρ := by
    have hh := mul_le_mul_of_nonneg_left hdiff hη.le
    rw [heDiff, hcsq] at hh
    have hp := hh.trans (hpenalty.trans (mul_le_mul_of_nonneg_left hroot (by norm_num)))
    convert hp using 1 <;> ring
  apply (min_le_right _ _).trans
  apply (div_le_iff₀ (by positivity : 0 < 192 * M * D)).mpr
  have hh := (div_le_iff₀ (by positivity : 0 < 96 * M)).mp hbudget
  nlinarith

noncomputable def uniformCutoff (C : ℝ) : ℝ := 1728 * C ^ 2
noncomputable def uniformScale (C : ℝ) : ℝ :=
  Real.sqrt ((1 + 16 * C ^ 2) * (1 + 36 * C ^ 2))
noncomputable def uniformMargin (C : ℝ) : ℝ :=
  min (1 / (2 * Real.sqrt (24 * uniformCutoff C)))
    (telEta (uniformCutoff C) / (192 * uniformCutoff C * uniformScale C))

theorem uniformCutoff_ge_one (C : ℝ) (hC : 1 ≤ C) : 1 ≤ uniformCutoff C := by
  dsimp [uniformCutoff]
  nlinarith

theorem uniformScale_pos (C : ℝ) : 0 < uniformScale C := by
  apply Real.sqrt_pos.mpr
  positivity

theorem uniformMargin_pos (C : ℝ) (hC : 1 ≤ C) : 0 < uniformMargin C := by
  have hM := uniformCutoff_ge_one C hC
  have hD := uniformScale_pos C
  have hη : 0 < telEta (uniformCutoff C) := by
    exact div_pos (telKappa_pos _ hM) (by norm_num)
  unfold uniformMargin
  apply lt_min <;> positivity

theorem uniformMargin_le_half (C : ℝ) (hC : 1 ≤ C) : uniformMargin C ≤ 1 / 2 := by
  apply (min_le_left _ _).trans
  have hM := uniformCutoff_ge_one C hC
  have hs : 1 ≤ Real.sqrt (24 * uniformCutoff C) := by
    apply (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).mpr
    nlinarith
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (24 * uniformCutoff C))).mpr
  linarith

/-- The explicit gamma in (absolute), with exactly the paper's M and D*. -/
theorem paper_uniform_margin (d τ : I → ℝ) (ξ y : I → ℂ)
    (hτ : ∀ i, 0 ≤ τ i) (hτd : ∀ i, τ i ≤ d i) (C ρ : ℝ)
    (hC : 1 ≤ C) (hρ : 0 ≤ ρ) (hmass : (∑ i, ‖y i‖ ^ 2) ≤ ρ ^ 2)
    (hZ : 1 / 12 ≤ ∑ i, τ i * ‖ξ i‖ ^ 2)
    (hZu : (∑ i, τ i * ‖ξ i‖ ^ 2) ≤ 1 + 36 * C ^ 2)
    (hYu : (∑ i, τ i * ‖y i‖ ^ 2) ≤ (1 + 16 * C ^ 2) * ρ ^ 2)
    (hfar : (∑ i ∈ Finset.univ.filter (fun i => uniformCutoff C < d i),
      τ i * ‖ξ i‖ ^ 2) ≤ 72 * C ^ 2 / uniformCutoff C)
    (hpenalty : telEta (uniformCutoff C) *
      (∑ i ∈ Finset.univ.filter (fun i => d i ≤ uniformCutoff C), ‖y i - ξ i‖ ^ 2) ≤
      2 * Real.sqrt ((∑ i, τ i * ‖ξ i‖ ^ 2) * (∑ i, τ i * ‖y i‖ ^ 2))) :
    uniformMargin C ≤ ρ := by
  have hM := uniformCutoff_ge_one C hC
  have hη : 0 < telEta (uniformCutoff C) := div_pos (telKappa_pos _ hM) (by norm_num)
  have hD := uniformScale_pos C
  have hDs : uniformScale C ^ 2 = (1 + 36 * C ^ 2) * (1 + 16 * C ^ 2) := by
    rw [uniformScale, Real.sq_sqrt (by positivity)]
    ring
  have hfar' : (∑ i ∈ Finset.univ.filter (fun i => uniformCutoff C < d i),
      τ i * ‖ξ i‖ ^ 2) ≤ 1 / 24 := by
    apply hfar.trans
    have hC0 : C ≠ 0 := by linarith
    dsimp [uniformCutoff]
    field_simp
    nlinarith
  exact uniform_margin_from_moments d τ ξ y hτ hτd (uniformCutoff C)
    (telEta (uniformCutoff C)) (uniformScale C) (1 + 36 * C ^ 2) (1 + 16 * C ^ 2)
    ρ (by linarith) hη hD (by positivity) (by positivity) hDs hρ hmass hZ hZu hYu hfar' hpenalty

end Proof
