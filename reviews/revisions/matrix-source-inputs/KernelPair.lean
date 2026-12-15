module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Tactic

set_option linter.style.header false

/-! Real Gram pairing for the single-group estimate in Section 4. -/

@[expose] public section

namespace Proof

open Matrix

variable {I : Type*} [Fintype I]

/-- The source pairing `[K,G]` on real matrices. -/
def kernelPair (K G : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, K i j * G i j

/-- The pairing is linear in its Gram-matrix argument. -/
def kernelPairLinear (K : Matrix I I ℝ) : Matrix I I ℝ →ₗ[ℝ] ℝ where
  toFun := kernelPair K
  map_add' G H := by simp [kernelPair, mul_add, Finset.sum_add_distrib]
  map_smul' r G := by
    simp only [kernelPair, smul_eq_mul, Matrix.smul_apply, RingHom.id_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem kernelPair_add_right (K G H : Matrix I I ℝ) :
    kernelPair K (G + H) = kernelPair K G + kernelPair K H := by
  exact (kernelPairLinear K).map_add G H

theorem kernelPair_sub_right (K G H : Matrix I I ℝ) :
    kernelPair K (G - H) = kernelPair K G - kernelPair K H := by
  exact (kernelPairLinear K).map_sub G H

theorem kernelPair_smul_right (r : ℝ) (K G : Matrix I I ℝ) :
    kernelPair K (r • G) = r * kernelPair K G := by
  exact (kernelPairLinear K).map_smul r G

theorem kernelPair_sum_right {S : Type*} [Fintype S] (K : Matrix I I ℝ) (G : S → Matrix I I ℝ) :
    kernelPair K (∑ s, G s) = ∑ s, kernelPair K (G s) := by
  exact map_sum (kernelPairLinear K) G Finset.univ

theorem kernelPair_symm (K G : Matrix I I ℝ) : kernelPair K G = kernelPair G K := by
  unfold kernelPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem kernelPair_add_left (K L G : Matrix I I ℝ) :
    kernelPair (K + L) G = kernelPair K G + kernelPair L G := by
  rw [kernelPair_symm, kernelPair_add_right, kernelPair_symm G K, kernelPair_symm G L]

theorem kernelPair_sub_left (K L G : Matrix I I ℝ) :
    kernelPair (K - L) G = kernelPair K G - kernelPair L G := by
  rw [kernelPair_symm, kernelPair_sub_right, kernelPair_symm G K, kernelPair_symm G L]

theorem kernelPair_smul_left (r : ℝ) (K G : Matrix I I ℝ) :
    kernelPair (r • K) G = r * kernelPair K G := by
  rw [kernelPair_symm, kernelPair_smul_right, kernelPair_symm G K]

/-- The Schur product theorem evaluated on the all-ones vector proves pairing positivity. -/
theorem kernelPair_nonneg (K G : Matrix I I ℝ) (hK : K.PosSemidef) (hG : G.PosSemidef) :
    0 ≤ kernelPair K G := by
  have h := (hK.hadamard hG).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simpa [kernelPair, dotProduct, mulVec, hadamard_apply] using h

theorem kernelPair_mono_right (K G H : Matrix I I ℝ) (hK : K.PosSemidef)
    (hGH : (H - G).PosSemidef) : kernelPair K G ≤ kernelPair K H := by
  have h := kernelPair_nonneg K (H - G) hK hGH
  rw [kernelPair_sub_right] at h
  linarith

theorem kernelPair_mono_left (K L G : Matrix I I ℝ) (hKL : (L - K).PosSemidef)
    (hG : G.PosSemidef) : kernelPair K G ≤ kernelPair L G := by
  rw [kernelPair_symm, kernelPair_symm L G]
  exact kernelPair_mono_right G K L hG hKL

/-- The constant kernel measures the squared norm of the sum of a vector family. -/
theorem kernelPair_one_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : I → E) : kernelPair (fun _ _ => 1) (gram ℝ x) = ‖∑ i, x i‖ ^ 2 := by
  simp only [kernelPair, gram_apply, one_mul]
  have h := real_inner_self_eq_norm_sq (∑ i, x i)
  simp only [sum_inner, inner_sum] at h
  rw [Finset.sum_comm] at h
  exact h

theorem kernelPair_hadamard (K L G : Matrix I I ℝ) :
    kernelPair (K ⊙ L) G = kernelPair K (L ⊙ G) := by
  unfold kernelPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [hadamard_apply]
  ring

end Proof
