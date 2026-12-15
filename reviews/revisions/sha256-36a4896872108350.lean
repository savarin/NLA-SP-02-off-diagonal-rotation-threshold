module

public import Proof.OperatorCompressionComplement
import Mathlib.Tactic

set_option linter.style.header false

/-! Bounded spectral integrals on eigenvectors and finite isometric matrix blocks. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open MeasureTheory ContinuousLinearMap
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem integral_apply_of_eigenvalue (P : PVM E) (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) (hP : P.Represents A) (x : A.domain) (c : ℝ)
    (hx : A x = (c : ℂ) • (x : E)) (f : ℝ → ℂ) (hf : Measurable f)
    (hb : ∃ C, ∀ t, ‖f t‖ ≤ C) : P.integral f hf hb (x : E) = f c • (x : E) := by
  have hh := P.integral_apply_congr_ae f (fun _ => f c) hf measurable_const hb
    ⟨‖f c‖, fun _ => le_rfl⟩ (x : E) (by
      filter_upwards [PVM.Represents.ae_eq_eigenvalue P A hA hP x c hx] with t ht
      rw [ht])
  rw [P.integral_const_eq, smul_apply, one_apply_eq_self] at hh
  exact hh

theorem integral_eq_proj_on_isometric_matrix_block {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (e : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] E)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (P : PVM E) (hP : P.Represents A)
    (hdom : ∀ x, e x ∈ A.domain)
    (hinter : ∀ x, A ⟨e x, hdom x⟩ = e ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M x))
    (f : ℝ → ℂ) (hf : Measurable f) (hb : ∃ C, ∀ t, ‖f t‖ ≤ C)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hselect : ∀ j, f (hM.eigenvalues j) = if hM.eigenvalues j ∈ S then 1 else 0)
    (x : EuclideanSpace ℂ (Fin n)) :
    P.integral f hf hb (e x) = P.proj S (e x) := by
  have heq : (P.integral f hf hb).toLinearMap.comp e.toLinearMap =
      (P.proj S).toLinearMap.comp e.toLinearMap := by
    apply hM.eigenvectorBasis.toBasis.ext
    intro j
    have heigen : A ⟨e (hM.eigenvectorBasis j), hdom _⟩ =
        (hM.eigenvalues j : ℂ) • e (hM.eigenvectorBasis j) := by
      rw [hinter]
      change e (Matrix.toEuclideanLin M (hM.eigenvectorBasis j)) = _
      rw [Proof.toEuclideanLin_eigenvectorBasis, map_smul]
    have hi := integral_apply_of_eigenvalue P A hA hP
      ⟨e (hM.eigenvectorBasis j), hdom _⟩ (hM.eigenvalues j) heigen f hf hb
    have hp := PVM.Represents.proj_apply_of_eigenvalue P A hA hP
      ⟨e (hM.eigenvectorBasis j), hdom _⟩ (hM.eigenvalues j) heigen S hS
    change P.integral f hf hb (e (hM.eigenvectorBasis j)) = P.proj S (e (hM.eigenvectorBasis j))
    exact hi.trans (by simpa only [hselect j] using hp.symm)
  exact congrArg (fun T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] E => T x) heq

end Proof.Operator
