module

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

-- The brief requires `module` on the first line.
set_option linter.style.header false

/-!
# Finite cancellation, Section 5

The consequence of (penalty) and (nonzero) needed for the catalog statement.
These are supporting implications: deriving their hypotheses from the matrices remains open.
-/

@[expose] public section

namespace Proof

open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E]

/-- A single finite cutoff contains all the old spectral points. -/
theorem finite_cutoff [Finite ι] (dist : ι → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s, dist s ≤ M := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨1 + ∑ s, |dist s|, ?_, ?_⟩
  · have h : 0 ≤ ∑ s, |dist s| := Finset.sum_nonneg fun s _ => abs_nonneg _
    linarith
  · intro s
    have h : |dist s| ≤ ∑ t, |dist t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (dist t)) (Finset.mem_univ s)
    exact (le_abs_self _).trans (by linarith)

variable [Fintype ι]

/-- If every finite cutoff has a positive penalty but zero budget, every component vanishes. -/
theorem eq_zero_of_zero_penalty (dist : ι → ℝ) (ξ : ι → E)
    (hpenalty : ∀ M : ℝ, 1 ≤ M → ∃ η : ℝ, 0 < η ∧
      η * (∑ s ∈ Finset.univ.filter (fun s => dist s ≤ M), ‖ξ s‖ ^ 2) ≤ 0) :
    ∀ s, ξ s = 0 := by
  classical
  obtain ⟨M, hM, hcut⟩ := finite_cutoff dist
  obtain ⟨η, hη, hpen⟩ := hpenalty M hM
  have hfilter : Finset.univ.filter (fun s => dist s ≤ M) = Finset.univ := by
    ext s
    simp [hcut s]
  rw [hfilter] at hpen
  have hsum_le : (∑ s, ‖ξ s‖ ^ 2) ≤ 0 := by
    have : η * (∑ s, ‖ξ s‖ ^ 2) ≤ η * 0 := by simpa using hpen
    exact (mul_le_mul_iff_right₀ hη).mp this
  intro s
  have hterm : ‖ξ s‖ ^ 2 ≤ ∑ t, ‖ξ t‖ ^ 2 :=
    Finset.single_le_sum (fun t _ => sq_nonneg ‖ξ t‖) (Finset.mem_univ s)
  have hn : ‖ξ s‖ = 0 := by nlinarith [norm_nonneg (ξ s)]
  exact norm_eq_zero.mp hn

/-- The positive mass in (nonzero) excludes `Y = 0` in (penalty). -/
theorem cancellation_mass_ne_zero (dist τ : ι → ℝ) (ξ : ι → E) (Z Y : ℝ)
    (hZ : 0 < Z) (hZeq : Z = ∑ s, τ s * ‖ξ s‖ ^ 2)
    (hpenalty : ∀ M : ℝ, 1 ≤ M → ∃ η : ℝ, 0 < η ∧
      η * (∑ s ∈ Finset.univ.filter (fun s => dist s ≤ M), ‖ξ s‖ ^ 2) ≤
        2 * Real.sqrt (Z * Y)) : Y ≠ 0 := by
  intro hY
  have hzero : ∀ s, ξ s = 0 := eq_zero_of_zero_penalty dist ξ fun M hM => by
    obtain ⟨η, hη, hp⟩ := hpenalty M hM
    refine ⟨η, hη, ?_⟩
    simpa [hY] using hp
  have : Z = 0 := by simp [hZeq, hzero]
  linarith

end Proof
