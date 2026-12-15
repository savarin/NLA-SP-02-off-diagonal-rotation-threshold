module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Proof.LaplaceKernel
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Rank-one lower bound for the Laplace kernel, Section 3

Subtracting the projection onto `exp(-h s)` gives the source's Cauchy–Schwarz lower bound.
The complete derivation was recorded before implementation in `../laplace-lower-bound.md`.
-/

@[expose] public section

namespace Proof

open Matrix MeasureTheory Set

private theorem exp_product (a b s : ℝ) :
    Real.exp (-a * s) * Real.exp (-b * s) = Real.exp (-(a + b) * s) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem integrable_exp_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ => Real.exp (-a * s) * Real.exp (-b * s)) (Ioi 0) := by
  simp_rw [exp_product]
  exact integrableOn_exp_mul_Ioi (by linarith : -(a + b) < 0) 0

private theorem integral_exp_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ s : ℝ in Ioi 0, Real.exp (-a * s) * Real.exp (-b * s)) = 1 / (a + b) := by
  simp_rw [exp_product]
  rw [integral_exp_mul_Ioi (by linarith : -(a + b) < 0) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- The rank-one Cauchy-kernel lower bound from the source's L² Cauchy–Schwarz argument. -/
theorem cauchy_kernel_rank_one_lower {ι : Type*} [Finite ι]
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) (h : ℝ) (hh : 0 < h) :
    Matrix.PosSemidef (fun i j => 1 / (x i + x j) -
      (2 * h) / ((h + x i) * (h + x j)) : Matrix ι ι ℝ) := by
  classical
  let v : ι → ℝ := fun i => 1 / (h + x i)
  let ψ : ι → ℝ → ℝ := fun i s => Real.exp (-x i * s) - (2 * h * v i) * Real.exp (-h * s)
  let F : ℝ → Matrix ι ι ℝ := fun s i j => ψ i s * ψ j s
  have hExpand (i j : ι) : (fun s => F s i j) = (fun s =>
      (Real.exp (-x i * s) * Real.exp (-x j * s) -
        (2 * h * v i) * (Real.exp (-h * s) * Real.exp (-x j * s))) -
        (2 * h * v j) * (Real.exp (-x i * s) * Real.exp (-h * s)) +
        ((2 * h * v i) * (2 * h * v j)) * (Real.exp (-h * s) * Real.exp (-h * s))) := by
    funext s
    dsimp [F, ψ]
    ring
  have hF (i j : ι) : IntegrableOn (fun s => F s i j) (Ioi 0) := by
    rw [hExpand]
    exact (((integrable_exp_product (hx i) (hx j)).sub
      ((integrable_exp_product hh (hx j)).const_mul _)).sub
      ((integrable_exp_product (hx i) hh).const_mul _)).add
      ((integrable_exp_product hh hh).const_mul _)
  have hEntry (i j : ι) : (∫ s in Ioi 0, F s i j) =
      1 / (x i + x j) - (2 * h) / ((h + x i) * (h + x j)) := by
    let A : ℝ → ℝ := fun s => Real.exp (-x i * s) * Real.exp (-x j * s)
    let B : ℝ → ℝ := fun s => (2 * h * v i) * (Real.exp (-h * s) * Real.exp (-x j * s))
    let C : ℝ → ℝ := fun s => (2 * h * v j) * (Real.exp (-x i * s) * Real.exp (-h * s))
    let D : ℝ → ℝ := fun s => ((2 * h * v i) * (2 * h * v j)) *
      (Real.exp (-h * s) * Real.exp (-h * s))
    have hA : IntegrableOn A (Ioi 0) := integrable_exp_product (hx i) (hx j)
    have hB : IntegrableOn B (Ioi 0) := (integrable_exp_product hh (hx j)).const_mul _
    have hC : IntegrableOn C (Ioi 0) := (integrable_exp_product (hx i) hh).const_mul _
    have hD : IntegrableOn D (Ioi 0) := (integrable_exp_product hh hh).const_mul _
    rw [hExpand]
    change (∫ s in Ioi 0, A s - B s - C s + D s) = _
    have hsplit := integral_add ((hA.sub hB).sub hC) hD
    have hsub₁ := integral_sub (hA.sub hB) hC
    have hsub₀ := integral_sub hA hB
    simp only [Pi.sub_apply] at hsplit hsub₁ hsub₀
    rw [hsplit, hsub₁, hsub₀]
    dsimp only [A, B, C, D]
    simp_rw [integral_const_mul]
    rw [integral_exp_product (hx i) (hx j), integral_exp_product hh (hx j),
      integral_exp_product (hx i) hh, integral_exp_product hh hh]
    dsimp [v]
    field_simp [(add_pos hh (hx i)).ne', (add_pos hh (hx j)).ne', hh.ne',
      (add_pos (hx i) hh).ne']; ring
  have hp (s : ℝ) : (F s).PosSemidef := by
    have heq : F s = vecMulVec (fun i => ψ i s) (star (fun i => ψ i s)) := by
      ext i j
      simp [F, vecMulVec]
    rw [heq]
    exact posSemidef_vecMulVec_self_star (fun i => ψ i s)
  have hInt := posSemidef_integral_real F (volume.restrict (Ioi 0)) hF hp
  have heq : (fun i j => ∫ s in Ioi 0, F s i j) =
      (fun i j => 1 / (x i + x j) - (2 * h) / ((h + x i) * (h + x j)) : Matrix ι ι ℝ) := by
    funext i j
    exact hEntry i j
  rw [heq] at hInt
  exact hInt

namespace GroupParameters

/-- The rank-one lower bound for g displayed before (mult), with the exact coefficient ρ. -/
theorem kernelG_rank_one_lower {ι : Type*} [Finite ι] (g : GroupParameters)
    (c : ℝ) (hc : 1 < 2 * g.t * (c ^ 2 - 1)) (u : ι → ℝ) (hu : ∀ i, |u i| < 1) :
    Matrix.PosSemidef (fun i j => g.kernelG (u i) (u j) -
      (g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2) /
        ((c ^ 2 - u i ^ 2) * (c ^ 2 - u j ^ 2)) : Matrix ι ι ℝ) := by
  let x : ι → ℝ := fun i => 1 / 2 + g.t * (1 - u i ^ 2)
  let h := g.t * (c ^ 2 - 1) - 1 / 2
  have hx (i : ι) : 0 < x i := by
    have hs := mul_pos g.t_pos (one_sub_sq_pos (hu i))
    dsimp [x]
    linarith
  have hh : 0 < h := by dsimp [h]; linarith
  have hden (i : ι) : c ^ 2 - u i ^ 2 ≠ 0 := by
    have heq : h + x i = g.t * (c ^ 2 - u i ^ 2) := by dsimp [h, x]; ring
    intro hi
    rw [hi, mul_zero] at heq
    linarith [hx i]
  let M : Matrix ι ι ℝ := fun i j => 1 / (x i + x j) - (2 * h) / ((h + x i) * (h + x j))
  let K : Matrix ι ι ℝ := fun i j => g.kernelG (u i) (u j) -
    (g.b * (2 * g.t * (c ^ 2 - 1) - 1) / g.t ^ 2) /
      ((c ^ 2 - u i ^ 2) * (c ^ 2 - u j ^ 2))
  have hk : (g.b • M).PosSemidef := (cauchy_kernel_rank_one_lower x hx h hh).smul g.b_pos.le
  have heq : g.b • M = K := by
    ext i j
    have heq₀ : x i + x j = 1 + g.t * (1 - u i ^ 2) + g.t * (1 - u j ^ 2) := by
      dsimp [x]
      ring
    have heq₁ (k : ι) : h + x k = g.t * (c ^ 2 - u k ^ 2) := by dsimp [h, x]; ring
    change g.b * (1 / (x i + x j) - (2 * h) / ((h + x i) * (h + x j))) = _
    rw [heq₀, heq₁, heq₁]
    dsimp only [K]
    unfold kernelG
    dsimp [h]
    field_simp [g.t_pos.ne', hden i, hden j,
      (g.kernelG_denominator_pos (hu i) (hu j)).ne']
  rw [heq] at hk
  exact hk

end GroupParameters
end Proof
