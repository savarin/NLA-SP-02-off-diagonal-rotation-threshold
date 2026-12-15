module

public import Proof.SpectralBounds
public import Proof.SeparationFlow
public import Proof.FourierKernel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

set_option linter.style.header false

/-! Section 6 separation: Fourier averaging in two spectral bases. -/

@[expose] public section

namespace Proof

open Matrix MeasureTheory NormedSpace FourierTransform
open scoped Classical Matrix.Norms.L2Operator FourierTransform

variable {n : ℕ}

theorem unitaryMatrix_star_mul (U : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    star (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Unitary.star_mul_self_of_mem U.prop

theorem unitaryMatrix_mul_star (U : unitary (Matrix (Fin n) (Fin n) ℂ)) :
    (U : Matrix (Fin n) (Fin n) ℂ) * star (U : Matrix (Fin n) (Fin n) ℂ) = 1 :=
  Unitary.mul_star_self_of_mem U.prop

noncomputable def mixedEntry (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
  { toLinearMap :=
      { toFun := fun X => (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * X *
          (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j
        map_add' := by intros; simp [mul_add, add_mul]
        map_smul' := by intros; simp [smul_mul_assoc, mul_smul_comm] }
    cont := by fun_prop }

theorem mixedEntry_ext (A B X Y : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ i j, mixedEntry A B hA hB i j X = mixedEntry A B hA hB i j Y) : X = Y := by
  have he : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * X *
      (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Y *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    exact h i j
  have hh := congrArg (fun Z => (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) * Z *
    star (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) he
  simp only [← mul_assoc, unitaryMatrix_mul_star, one_mul] at hh
  simpa only [mul_assoc, unitaryMatrix_mul_star, mul_one] using hh

theorem mixedEntry_flow (A B X : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i j : Fin n) (t : ℝ) :
    mixedEntry A B hA hB i j (spectralFlow A (-t) * X * spectralFlow B t) =
      Complex.exp ((t : ℂ) * Complex.I * ((hB.eigenvalues j : ℂ) - hA.eigenvalues i)) *
        mixedEntry A B hA hB i j X := by
  simp only [mixedEntry, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, spectralFlow_diagonal A hA, spectralFlow_diagonal B hB]
  simp only [← mul_assoc, unitaryMatrix_star_mul, one_mul]
  simp only [mul_assoc, unitaryMatrix_star_mul, mul_one]
  simp only [← mul_assoc]
  simp only [mul_diagonal]
  simp only [mul_assoc, diagonal_mul, Complex.ofReal_neg]
  rw [mul_comm (Complex.exp _) _, mul_assoc, ← Complex.exp_add, mul_comm]
  congr 1
  congr 1 <;> ring

theorem mixedEntry_projection_product (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ) (i j : Fin n) :
    mixedEntry A B hA hB i j (spectralProjection A hA S * spectralProjection B hB T) =
      (if hA.eigenvalues i ∈ S then (1 : ℂ) else 0) *
      (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)) i j *
      (if hB.eigenvalues j ∈ T then (1 : ℂ) else 0) := by
  classical
  simp only [mixedEntry, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    spectralProjection]
  simp only [← mul_assoc, unitaryMatrix_star_mul, one_mul]
  simp only [mul_assoc, unitaryMatrix_star_mul, mul_one]
  simp only [← mul_assoc]
  simp only [mul_diagonal]
  simp [mul_assoc, diagonal_mul]

theorem separation_average_zero (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ) (l : ℝ) (hl : 0 < l)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, l ≤ |s - t|)
    (k : SchwartzMap ℝ ℂ) (hk : ∀ ξ : ℝ, 1 ≤ |ξ| → (𝓕 (k : ℝ → ℂ)) ξ = 0) :
    (∫ t : ℝ, k t • (spectralFlow A (-(2 * Real.pi * t / l)) *
      (spectralProjection A hA S * spectralProjection B hB T) *
      spectralFlow B (2 * Real.pi * t / l))) = 0 := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  let X := spectralProjection A hA S * spectralProjection B hB T
  have hi : Integrable (fun t : ℝ => k t • (spectralFlow A (-(2 * Real.pi * t / l)) *
      X * spectralFlow B (2 * Real.pi * t / l))) := by
    apply Integrable.mono' (k.integrable.norm.mul_const ‖X‖)
    · apply Continuous.aestronglyMeasurable
      unfold spectralFlow
      fun_prop
    · filter_upwards [] with t
      simp only [norm_smul, spectralFlow_mul_norm _ _ hB, spectralFlow_norm_mul _ _ hA]
      exact le_rfl
  apply mixedEntry_ext A B _ 0 hA hB
  intro i j
  rw [← ContinuousLinearMap.integral_comp_comm _ hi]
  simp only [map_zero, map_smul, mixedEntry_flow]
  have hscalar : (∫ t : ℝ, k t *
      Complex.exp (((2 * Real.pi * t / l : ℝ) : ℂ) * Complex.I *
        ((hB.eigenvalues j : ℂ) - hA.eigenvalues i))) * mixedEntry A B hA hB i j X = 0 := by
    by_cases hS : hA.eigenvalues i ∈ S
    · by_cases hT : hB.eigenvalues j ∈ T
      · have hf := hk ((hA.eigenvalues i - hB.eigenvalues j) / l) (by
          rw [abs_div, abs_of_pos hl]
          exact (le_div_iff₀ hl).mpr (by simpa using hsep _ hS _ hT))
        rw [Real.fourier_real_eq_integral_exp_smul] at hf
        have he : (fun t : ℝ => k t *
            Complex.exp (((2 * Real.pi * t / l : ℝ) : ℂ) * Complex.I *
              ((hB.eigenvalues j : ℂ) - hA.eigenvalues i))) =
            (fun t : ℝ => Complex.exp (((-2 * Real.pi * t *
              ((hA.eigenvalues i - hB.eigenvalues j) / l) : ℝ) : ℂ) * Complex.I) • k t) := by
          funext t
          simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
            Complex.ofReal_neg, Complex.ofReal_ofNat]
          rw [mul_comm (k t)]
          congr 1
          congr 1 <;> ring
        rw [he, hf, zero_mul]
      · simp [X, mixedEntry_projection_product, hT]
    · simp [X, mixedEntry_projection_product, hS]
  simpa only [smul_eq_mul, ← mul_assoc, integral_mul_const] using hscalar

theorem fourier_displacement_bound (A B X : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (l : ℝ) (hl : 0 < l)
    (k : SchwartzMap ℝ ℂ) (hmass : (∫ t : ℝ, k t) = 1)
    (hmoment : Integrable (fun t : ℝ => |t| * ‖k t‖))
    (havg : (∫ t : ℝ, k t • (spectralFlow A (-(2 * Real.pi * t / l)) * X *
      spectralFlow B (2 * Real.pi * t / l))) = 0) :
    ‖X‖ ≤ (2 * Real.pi * (∫ t : ℝ, |t| * ‖k t‖) / l) * ‖X * B - A * X‖ := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  let F := fun t : ℝ => spectralFlow A (-(2 * Real.pi * t / l)) * X *
    spectralFlow B (2 * Real.pi * t / l)
  have hiF : Integrable (fun t : ℝ => k t • F t) := by
    apply Integrable.mono' (k.integrable.norm.mul_const ‖X‖)
    · apply Continuous.aestronglyMeasurable
      dsimp [F, spectralFlow]
      fun_prop
    · filter_upwards [] with t
      simp only [F, norm_smul, spectralFlow_mul_norm _ _ hB, spectralFlow_norm_mul _ _ hA]
      exact le_rfl
  have he : (∫ t : ℝ, k t • (X - F t)) = X := by
    simp_rw [smul_sub]
    rw [integral_sub (k.integrable.smul_const X) hiF, integral_smul_const, hmass]
    simpa [F, havg]
  have hb := norm_integral_le_of_norm_le (f := fun t : ℝ => k t • (X - F t))
    (hmoment.mul_const (2 * Real.pi / l * ‖X * B - A * X‖)) (by
      filter_upwards [] with t
      rw [norm_smul, norm_sub_rev]
      apply le_trans (mul_le_mul_of_nonneg_left
        (conjugation_displacement A B X hA hB (2 * Real.pi * t / l)) (norm_nonneg _))
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hl, abs_of_pos Real.pi_pos]
      norm_num
      ring_nf
      exact le_rfl)
  rw [integral_mul_const] at hb
  rw [he] at hb
  convert hb using 1 <;> ring

theorem spectralProjection_commutes_matrix (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (S : Set ℝ) :
    spectralProjection A hA S * A = A * spectralProjection A hA S := by
  apply toEuclideanLin.injective
  apply LinearMap.ext
  intro z
  simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using spectralProjection_commutes_apply A hA S z

/-- The paper's dimension-independent separation estimate for arbitrary spectral sets. -/
theorem exists_spectral_separation_constant :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Set ℝ) (l : ℝ),
      0 < l → (∀ s ∈ S, ∀ t ∈ T, l ≤ |s - t|) →
      ‖spectralProjection A hA S * spectralProjection B hB T‖ ≤ C * ‖B - A‖ / l := by
  obtain ⟨k, hmass, hcut, hmoment, C, hC, hCeq⟩ := exists_separation_fourier_kernel
  refine ⟨C, hC, ?_⟩
  intro n A B hA hB S T l hl hsep
  let P := spectralProjection A hA S
  let Q := spectralProjection B hB T
  have hp := spectralProjection_commutes_matrix A hA S
  have hq := spectralProjection_commutes_matrix B hB T
  have he : (P * Q) * B - A * (P * Q) = P * (B - A) * Q := by
    change (P * Q) * B - A * (P * Q) = _
    have hp' : P * A = A * P := hp
    have hq' : Q * B = B * Q := hq
    rw [mul_assoc P Q B, hq', ← mul_assoc A P Q, ← hp']
    noncomm_ring
  have hD : ‖(P * Q) * B - A * (P * Q)‖ ≤ ‖B - A‖ := by
    rw [he]
    calc
      ‖P * (B - A) * Q‖ ≤ ‖P‖ * ‖B - A‖ * ‖Q‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖B - A‖ * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (spectralProjection_norm_le A hA S) (norm_nonneg _))
        (spectralProjection_norm_le B hB T) (norm_nonneg _) (by positivity)
      _ = ‖B - A‖ := by ring
  have hmain := fourier_displacement_bound A B (P * Q) hA hB l hl k hmass hmoment
    (separation_average_zero A B hA hB S T l hl hsep k hcut)
  have hm : 0 ≤ ∫ t : ℝ, |t| * ‖k t‖ := integral_nonneg fun t =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hc0 : 0 ≤ 2 * Real.pi * (∫ t : ℝ, |t| * ‖k t‖) / l :=
    div_nonneg (mul_nonneg (by positivity) hm) hl.le
  apply hmain.trans
  calc
    (2 * Real.pi * (∫ t : ℝ, |t| * ‖k t‖) / l) * ‖P * Q * B - A * (P * Q)‖ ≤
        (2 * Real.pi * (∫ t : ℝ, |t| * ‖k t‖) / l) * ‖B - A‖ :=
      mul_le_mul_of_nonneg_left hD hc0
    _ ≤ C * ‖B - A‖ / l := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hl.le
      rw [hCeq]
      nlinarith [norm_nonneg (B - A)]

end Proof
