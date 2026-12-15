module

public import Proof.SpectralBounds
public import Proof.GroupParameters
import Mathlib.Tactic

set_option linter.style.header false

/-! Orthogonal spectral decomposition inside a strict real band. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Parametrize the actual spectral components by nodes in (−1,1), including zero components. -/
theorem spectral_band_decomposition (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (g : GroupParameters) (c : ℝ) (z : EuclideanSpace ℂ (Fin n))
    (hz : toEuclideanLin (spectralProjection B hB {t | |t - c| < g.a}) z = z) :
    ∃ (u : Fin n → ℝ) (x : Fin n → EuclideanSpace ℂ (Fin n)),
      (∀ i, |u i| < 1) ∧
      (∀ i, toEuclideanLin B (x i) = ((c + g.a * u i : ℝ) : ℂ) • x i) ∧ (∑ i, x i) = z := by
  let b := hB.eigenvectorBasis
  let μ := hB.eigenvalues
  let u (i : Fin n) : ℝ := if |μ i - c| < g.a then (μ i - c) / g.a else 0
  let x (i : Fin n) : EuclideanSpace ℂ (Fin n) := inner ℂ (b i) z • b i
  have hu (i : Fin n) : |u i| < 1 := by
    dsimp [u]
    split_ifs with hi
    · rw [abs_div, abs_of_pos g.a_pos, div_lt_one g.a_pos]
      exact hi
    · norm_num
  have heig (i : Fin n) : toEuclideanLin B (x i) =
      ((c + g.a * u i : ℝ) : ℂ) • x i := by
    by_cases hi : |μ i - c| < g.a
    · have heq : c + g.a * u i = μ i := by
        dsimp [u]
        rw [if_pos hi, mul_div_cancel₀ _ g.a_pos.ne']
        ring
      rw [heq]
      dsimp [x, b]
      rw [map_smul, toEuclideanLin_eigenvectorBasis]
      module
    · have hzero : inner ℂ (b i) z = 0 :=
        spectralProjection_support B hB {t | |t - c| < g.a} z hz i hi
      simp [x, hzero]
  exact ⟨u, x, hu, heig, b.sum_repr' z⟩

end Proof
