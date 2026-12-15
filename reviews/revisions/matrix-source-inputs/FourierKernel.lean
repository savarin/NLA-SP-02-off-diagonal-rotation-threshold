module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic

set_option linter.style.header false

/-! Section 6: the actual Schwartz kernel obtained by inverse Fourier transform of a smooth bump. -/

@[expose] public section

namespace Proof

open MeasureTheory FourierTransform
open scoped FourierTransform Topology

/-- The paper's cutoff kernel exists, has integral one, and has an integrable first absolute moment.
Mathlib uses exp(−2πitξ); the harmless factor 2π is absorbed in the separation constant. -/
theorem exists_separation_fourier_kernel :
    ∃ k : SchwartzMap ℝ ℂ,
      (∫ t : ℝ, k t) = 1 ∧
      (∀ ξ : ℝ, 1 ≤ |ξ| → (𝓕 (k : ℝ → ℂ)) ξ = 0) ∧
      Integrable (fun t : ℝ => |t| * ‖k t‖) ∧
      ∃ C : ℝ, 1 ≤ C ∧ C = 1 + 2 * Real.pi * ∫ t : ℝ, |t| * ‖k t‖ := by
  obtain ⟨φ, hsupp, hc, hdiff, _hrange, hφ0⟩ :=
    exists_contDiff_tsupport_subset (E := ℝ) (n := ⊤)
      (show Set.Ioo (-1 : ℝ) 1 ∈ nhds 0 from isOpen_Ioo.mem_nhds (by constructor <;> norm_num))
  have hcψ : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  let ψ : SchwartzMap ℝ ℂ := hcψ.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hdiff)
  let k : SchwartzMap ℝ ℂ := 𝓕⁻ ψ
  have hFT (ξ : ℝ) : (𝓕 (k : ℝ → ℂ)) ξ = ψ ξ := by
    change (𝓕 k : SchwartzMap ℝ ℂ) ξ = ψ ξ
    dsimp [k]
    rw [fourier_fourierInv_eq]
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · have h := hFT 0
    rw [Real.fourier_real_eq_integral_exp_smul] at h
    simpa [ψ, hφ0] using h
  · intro ξ hξ
    rw [hFT]
    have hz : φ ξ = 0 := by
      by_contra h
      have hmem : ξ ∈ Function.support φ := h
      have hball := hsupp (subset_tsupport φ hmem)
      have habs : |ξ| < 1 := abs_lt.mpr hball
      linarith
    simp [ψ, hz]
  · simpa only [pow_one, Real.norm_eq_abs] using k.integrable_pow_mul volume 1
  · refine ⟨1 + 2 * Real.pi * ∫ t : ℝ, |t| * ‖k t‖, ?_, rfl⟩
    have hm : 0 ≤ ∫ t : ℝ, |t| * ‖k t‖ := integral_nonneg fun t =>
      mul_nonneg (abs_nonneg t) (norm_nonneg _)
    nlinarith [Real.pi_pos]

end Proof
