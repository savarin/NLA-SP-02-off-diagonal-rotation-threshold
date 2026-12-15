module

public import Proof.KernelPair
public import Proof.FullKernelInequality
public import Proof.GramPairing
import Mathlib.Tactic

set_option linter.style.header false

/-! The single-group kernel pairing in Section 4, in real Gram coordinates. -/

@[expose] public section

namespace Proof.GroupParameters

open Matrix

variable {I : Type*} [Fintype I] (g : GroupParameters) (u : I → ℝ)

noncomputable def energyKernel (r : ℝ) : Matrix I I ℝ :=
  fun i j => (r + g.a * u i) * (r + g.a * u j)
noncomputable def signedKernel (r : ℝ) : Matrix I I ℝ :=
  fun i j => 2 * r + g.a * (u i + u j)
noncomputable def crossKernel : Matrix I I ℝ :=
  fun i j => -g.a * (u i + u j) * g.kernelA (u i) (u j) / 2
noncomputable def sigmaKernel (r : ℝ) : Matrix I I ℝ :=
  fun i j => (r ^ 2 - g.H ^ 2) * g.kernelA (u i) (u j)
noncomputable def tauKernel (r : ℝ) : Matrix I I ℝ :=
  fun i j => ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
    (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j)

/-- The σ-row scalar simplification lifted to the Gram pairing. -/
theorem sigmaKernel_pair (hu : ∀ i, |u i| < 1) (r : ℝ) (G : Matrix I I ℝ) :
    kernelPair (g.sigmaKernel u r) G =
      kernelPair (fun i j => g.kernelA (u i) (u j)) (g.energyKernel u r ⊙ G) -
        (3 / 4) * kernelPair (fun i j => g.kernelB (u i) (u j)) G +
          kernelPair (g.crossKernel u) (g.signedKernel u r ⊙ G) := by
  let A : Matrix I I ℝ := fun i j => g.kernelA (u i) (u j)
  let B : Matrix I I ℝ := fun i j => g.kernelB (u i) (u j)
  have heq : g.sigmaKernel u r = A ⊙ g.energyKernel u r - (3 / 4 : ℝ) • B +
      g.crossKernel u ⊙ g.signedKernel u r := by
    ext i j
    have h := g.sigma_pairing_identity r (hu i) (hu j)
    change (r ^ 2 - g.H ^ 2) * g.kernelA (u i) (u j) =
      g.kernelA (u i) (u j) * ((r + g.a * u i) * (r + g.a * u j)) -
        (3 / 4) * g.kernelB (u i) (u j) +
          (-g.a * (u i + u j) * g.kernelA (u i) (u j) / 2) * (2 * r + g.a * (u i + u j))
    linear_combination -h
  rw [heq, kernelPair_add_left, kernelPair_sub_left, kernelPair_smul_left,
    kernelPair_hadamard, kernelPair_hadamard]

/-- The Σ-row scalar simplification lifted to the Gram pairing. -/
theorem tauKernel_pair (hu : ∀ i, |u i| < 1) (r : ℝ) (G : Matrix I I ℝ) :
    kernelPair (g.tauKernel u r) G =
      kernelPair (fun i j => g.kernelB (u i) (u j)) (g.energyKernel u r ⊙ G) -
        (3 / 4) * kernelPair (fun i j => g.kernelA (u i) (u j)) G -
          kernelPair (g.crossKernel u) (g.signedKernel u r ⊙ G) := by
  let A : Matrix I I ℝ := fun i j => g.kernelA (u i) (u j)
  let B : Matrix I I ℝ := fun i j => g.kernelB (u i) (u j)
  have heq : g.tauKernel u r = B ⊙ g.energyKernel u r - (3 / 4 : ℝ) • A -
      g.crossKernel u ⊙ g.signedKernel u r := by
    ext i j
    have h := g.tau_pairing_identity r (hu i) (hu j)
    change ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
      (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) =
      g.kernelB (u i) (u j) * ((r + g.a * u i) * (r + g.a * u j)) -
        (3 / 4) * g.kernelA (u i) (u j) -
          (-g.a * (u i + u j) * g.kernelA (u i) (u j) / 2) * (2 * r + g.a * (u i + u j))
    linear_combination -h
  rw [heq, kernelPair_sub_left, kernelPair_sub_left, kernelPair_smul_left,
    kernelPair_hadamard, kernelPair_hadamard]

/-- The σ rows have nonnegative contribution. -/
theorem sigmaKernel_pair_nonneg (hu : ∀ i, |u i| < 1) (r : ℝ) (hr : g.H ≤ |r|)
    (G : Matrix I I ℝ) (hG : G.PosSemidef) : 0 ≤ kernelPair (g.sigmaKernel u r) G := by
  have hs : 0 ≤ r ^ 2 - g.H ^ 2 := by nlinarith [sq_abs r, g.H_pos, abs_nonneg r]
  have hK := (g.kernelA_posSemidef u hu).smul hs
  exact kernelPair_nonneg _ G hK hG

/-- The Σ contribution dominates the source window weight before dividing by 2H. -/
theorem tauKernel_pair_lower (hu : ∀ i, |u i| < 1) (r : ℝ)
    (hr : |r| ≤ g.h ∨ g.h + 2 ≤ |r|) (G : Matrix I I ℝ) (hG : G.PosSemidef) :
    (r ^ 2 - g.H ^ 2) * kernelPair (fun _ _ => 1) G ≤ kernelPair (g.tauKernel u r) G := by
  let T := g.tauKernel u r
  let O : Matrix I I ℝ := fun _ _ => 1
  have hK := g.kernel_inequality r hr u hu
  have heq : T - (r ^ 2 - g.H ^ 2) • O = (fun i j =>
      ((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
        (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j) - (r ^ 2 - g.H ^ 2) : Matrix I I ℝ) := by
    ext i j
    change (((r + g.a * u i) * (r + g.a * u j) - 3 / 4) * g.kernelF (u i) (u j) +
      (g.H ^ 2 - r ^ 2) * g.kernelA (u i) (u j)) - (r ^ 2 - g.H ^ 2) * 1 = _
    ring
  rw [← heq] at hK
  have h := kernelPair_mono_left ((r ^ 2 - g.H ^ 2) • O) T G hK hG
  rw [kernelPair_smul_left] at h
  exact h

/-- The signed Gram pairing bounds the total τ contribution before its kernel lower bound. -/
theorem single_group_tau_budget {S T : Type*} [Fintype S] [Fintype T]
    (hu : ∀ i, |u i| < 1) (r₀ : S → ℝ) (r₁ : T → ℝ)
    (G₀ : S → Matrix I I ℝ) (G₁ : T → Matrix I I ℝ)
    (hG₀ : ∀ s, (G₀ s).PosSemidef) (hG₁ : ∀ t, (G₁ t).PosSemidef)
    (hr₀ : ∀ s, g.H ≤ |r₀ s|)
    (h₀ : ((3 / 4 : ℝ) • (∑ t, G₁ t) - ∑ s, g.energyKernel u (r₀ s) ⊙ G₀ s).PosSemidef)
    (h₁ : ((3 / 4 : ℝ) • (∑ s, G₀ s) - ∑ t, g.energyKernel u (r₁ t) ⊙ G₁ t).PosSemidef)
    (hsigned : (∑ s, g.signedKernel u (r₀ s) ⊙ G₀ s) =
      ∑ t, g.signedKernel u (r₁ t) ⊙ G₁ t) :
    (∑ t, kernelPair (g.tauKernel u (r₁ t)) (G₁ t)) ≤ 0 := by
  let A : Matrix I I ℝ := fun i j => g.kernelA (u i) (u j)
  let B : Matrix I I ℝ := fun i j => g.kernelB (u i) (u j)
  let R := g.crossKernel u
  have hp₀ := kernelPair_nonneg A _ (g.kernelA_posSemidef u hu) h₀
  have hp₁ := kernelPair_nonneg B _ (g.kernelB_posSemidef u hu) h₁
  rw [kernelPair_sub_right, kernelPair_smul_right, kernelPair_sum_right,
    kernelPair_sum_right] at hp₀ hp₁
  have hsign := congrArg (kernelPair R) hsigned
  rw [kernelPair_sum_right, kernelPair_sum_right] at hsign
  have hσ : (∑ s, kernelPair (g.sigmaKernel u (r₀ s)) (G₀ s)) =
      (∑ s, kernelPair A (g.energyKernel u (r₀ s) ⊙ G₀ s)) -
        (3 / 4) * (∑ s, kernelPair B (G₀ s)) +
          ∑ s, kernelPair R (g.signedKernel u (r₀ s) ⊙ G₀ s) := by
    simp_rw [g.sigmaKernel_pair u hu]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hτ : (∑ t, kernelPair (g.tauKernel u (r₁ t)) (G₁ t)) =
      (∑ t, kernelPair B (g.energyKernel u (r₁ t) ⊙ G₁ t)) -
        (3 / 4) * (∑ t, kernelPair A (G₁ t)) -
          ∑ t, kernelPair R (g.signedKernel u (r₁ t) ⊙ G₁ t) := by
    simp_rw [g.tauKernel_pair u hu]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbudget : (∑ s, kernelPair (g.sigmaKernel u (r₀ s)) (G₀ s)) +
      (∑ t, kernelPair (g.tauKernel u (r₁ t)) (G₁ t)) ≤ 0 := by
    rw [hσ, hτ]
    linarith
  have hσnonneg : 0 ≤ ∑ s, kernelPair (g.sigmaKernel u (r₀ s)) (G₀ s) :=
    Finset.sum_nonneg fun s _ => g.sigmaKernel_pair_nonneg u hu (r₀ s) (hr₀ s) (G₀ s) (hG₀ s)
  have hτle : (∑ t, kernelPair (g.tauKernel u (r₁ t)) (G₁ t)) ≤ 0 := by linarith
  exact hτle

/-- The full one-group moment inequality from the two Gram inequalities and signed identity. -/
theorem single_group_gram_bound {S T : Type*} [Fintype S] [Fintype T]
    (hu : ∀ i, |u i| < 1) (r₀ : S → ℝ) (r₁ : T → ℝ)
    (G₀ : S → Matrix I I ℝ) (G₁ : T → Matrix I I ℝ)
    (hG₀ : ∀ s, (G₀ s).PosSemidef) (hG₁ : ∀ t, (G₁ t).PosSemidef)
    (hr₀ : ∀ s, g.H ≤ |r₀ s|) (hr₁ : ∀ t, |r₁ t| ≤ g.h ∨ g.h + 2 ≤ |r₁ t|)
    (h₀ : ((3 / 4 : ℝ) • (∑ t, G₁ t) - ∑ s, g.energyKernel u (r₀ s) ⊙ G₀ s).PosSemidef)
    (h₁ : ((3 / 4 : ℝ) • (∑ s, G₀ s) - ∑ t, g.energyKernel u (r₁ t) ⊙ G₁ t).PosSemidef)
    (hsigned : (∑ s, g.signedKernel u (r₀ s) ⊙ G₀ s) =
      ∑ t, g.signedKernel u (r₁ t) ⊙ G₁ t) :
    (∑ t, (r₁ t ^ 2 - g.H ^ 2) * kernelPair (fun _ _ => 1) (G₁ t)) ≤ 0 := by
  have hτle := g.single_group_tau_budget u hu r₀ r₁ G₀ G₁ hG₀ hG₁ hr₀ h₀ h₁ hsigned
  have hlower := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) =>
    g.tauKernel_pair_lower u hu (r₁ t) (hr₁ t) (G₁ t) (hG₁ t))
  exact hlower.trans hτle

end Proof.GroupParameters
