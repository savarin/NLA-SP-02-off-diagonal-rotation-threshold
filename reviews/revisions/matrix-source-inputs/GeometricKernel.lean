module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Positive reciprocal kernels, Section 3

A pointwise geometric series, with each power positive by the Schur product theorem.
The constant term also gives the lower bound by the constant kernel `1/p`.
-/

@[expose] public section

namespace Proof

open Matrix

variable {ι : Type*}

/-- Pointwise powers, rather than matrix powers. -/
def pointwisePower (H : Matrix ι ι ℝ) (k : ℕ) : Matrix ι ι ℝ := fun i j => (H i j) ^ k

/-- Every pointwise natural power of a positive kernel is positive. -/
theorem pointwisePower_posSemidef (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (k : ℕ) :
    (pointwisePower H k).PosSemidef := by
  induction k with
  | zero =>
    have heq : pointwisePower H 0 = vecMulVec (fun _ : ι => (1 : ℝ))
        (star (fun _ : ι => (1 : ℝ))) := by
      ext i j
      simp [pointwisePower, vecMulVec]
    rw [heq]
    exact posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℝ))
  | succ k hk =>
    have heq : pointwisePower H (k + 1) = pointwisePower H k ⊙ H := by
      ext i j
      simp [pointwisePower, hadamard_apply, pow_succ]
    rw [heq]
    exact hk.hadamard hH

/-- A reciprocal kernel and its remainder after removing the constant geometric term. -/
theorem reciprocal_kernel_posSemidef (p : ℝ) (hp : 0 < p) (H : Matrix ι ι ℝ)
    (hH : H.PosSemidef) (habs : ∀ i j, |H i j| < p) :
    Matrix.PosSemidef (fun i j => 1 / (p - H i j) : Matrix ι ι ℝ) ∧
      Matrix.PosSemidef ((fun i j => 1 / (p - H i j)) -
        (fun _ _ => 1 / p) : Matrix ι ι ℝ) := by
  let T : Matrix ι ι ℝ := fun i j => H i j / p
  let term (k : ℕ) : Matrix ι ι ℝ := p⁻¹ • pointwisePower T k
  let F : Matrix ι ι ℝ := fun i j => 1 / (p - H i j)
  have hT : T.PosSemidef := by
    have heq : T = p⁻¹ • H := by ext i j; simp [T, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact hH.smul (inv_pos.mpr hp).le
  have hterm (k : ℕ) : (term k).PosSemidef :=
    (pointwisePower_posSemidef T hT k).smul (inv_pos.mpr hp).le
  have hseries (i j : ι) : HasSum (fun k => term k i j) (F i j) := by
    have hnorm : |H i j / p| < 1 := by
      rw [abs_div, abs_of_pos hp, div_lt_one hp]
      exact habs i j
    have hg := (hasSum_geometric_of_abs_lt_one hnorm).mul_left p⁻¹
    have hden : p - H i j ≠ 0 := by
      have h := habs i j
      have h₀ := le_abs_self (H i j)
      linarith
    have heq : p⁻¹ * (1 - H i j / p)⁻¹ = 1 / (p - H i j) := by
      field_simp
    rw [heq] at hg
    exact hg
  have hsum : HasSum term F := Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => hseries i j
  have htail : HasSum (fun k => term (k + 1)) (F - term 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hsum
  have hzero : term 0 = (fun _ _ => 1 / p : Matrix ι ι ℝ) := by
    ext i j
    simp [term, pointwisePower, one_div]
  refine ⟨_root_.PosSemidef.of_hasSum hsum hterm, ?_⟩
  have hpos := _root_.PosSemidef.of_hasSum htail (fun k => hterm (k + 1))
  rw [hzero] at hpos
  exact hpos

end Proof
