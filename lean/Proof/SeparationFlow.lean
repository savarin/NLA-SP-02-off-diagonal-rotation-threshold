module

public import Proof.SpectralProjection
public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic

set_option linter.style.header false

/-! The unitary-conjugation derivative estimate used in Section 6 separation. -/

@[expose] public section

namespace Proof

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

noncomputable def spectralFlow (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :=
  exp (t • (Complex.I • A))

theorem spectralFlow_unitary (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (t : ℝ) :
    spectralFlow A t ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff]
  simp only [star_smul, star_trivial, (isHermitian_iff_isSelfAdjoint.mp hA).star_eq, Complex.star_def, Complex.conj_I,
    neg_smul, smul_neg]

theorem spectralFlow_norm_mul (A X : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (t : ℝ) : ‖spectralFlow A t * X‖ = ‖X‖ :=
  CStarRing.norm_coe_unitary_mul ⟨_, spectralFlow_unitary A hA t⟩ X

theorem spectralFlow_mul_norm (A X : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (t : ℝ) : ‖X * spectralFlow A t‖ = ‖X‖ :=
  CStarRing.norm_mul_coe_unitary X ⟨_, spectralFlow_unitary A hA t⟩

theorem conjugation_derivative (A B X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => spectralFlow A (-u) * X * spectralFlow B u)
      (spectralFlow A (-t) * (Complex.I • (X * B - A * X)) * spectralFlow B t) t := by
  have hleft := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • A) (-t)).scomp t
    (hasDerivAt_id t).neg
  have hright := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • B) t
  convert (hleft.mul_const X).mul hright using 1 <;>
    simp [spectralFlow, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub,
      mul_sub, sub_mul, sub_eq_add_neg, neg_add_eq_sub, mul_add, add_mul, mul_neg, neg_mul,
      Function.comp_def, Pi.mul_apply]
  funext u
  simp [mul_assoc]


theorem conjugation_displacement (A B X : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    ‖spectralFlow A (-t) * X * spectralFlow B t - X‖ ≤ |t| * ‖X * B - A * X‖ := by
  have hd := conjugation_derivative A B X
  have hb (u : ℝ) : ‖deriv (fun v : ℝ => spectralFlow A (-v) * X * spectralFlow B v) u‖ ≤
      ‖X * B - A * X‖ := by
    rw [(hd u).deriv, spectralFlow_mul_norm _ _ hB, spectralFlow_norm_mul _ _ hA]
    simp [norm_smul]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (hd u).differentiableAt) (fun u _ => hb u)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa [spectralFlow, Real.norm_eq_abs, mul_comm] using h

theorem spectralFlow_diagonal (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (t : ℝ) :
    spectralFlow A t = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      diagonal (fun j => Complex.exp ((t : ℂ) * Complex.I * (hA.eigenvalues j : ℂ))) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℂ _
  have hs : t • (Complex.I • A) =
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        (t • (Complex.I • diagonal (fun j => (hA.eigenvalues j : ℂ)))) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp only [smul_mul_assoc, mul_smul_comm, Function.comp_def]
    rfl
  rw [spectralFlow, hs]
  have he := NormedSpace.exp_units_conj (Unitary.toUnits hA.eigenvectorUnitary)
    (t • (Complex.I • diagonal (fun j => (hA.eigenvalues j : ℂ))))
  dsimp [Unitary.toUnits] at he
  rw [he]
  congr 2
  rw [← diagonal_smul, ← diagonal_smul, exp_diagonal]
  ext i j
  simp [Pi.exp_def, Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_assoc]

end Proof
