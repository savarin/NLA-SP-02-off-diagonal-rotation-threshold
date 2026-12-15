module

public import Proof.GroupCancellation
public import Proof.Penalty
import Mathlib.Tactic

set_option linter.style.header false

/-! Equations (nonzero) and (penalty): aggregate the paper's quantitative group estimates. -/

@[expose] public section

namespace Proof

open scoped Classical

variable {I S E : Type*} [Fintype I] [Fintype S] [NormedAddCommGroup E]

/-- Sum the one-group energies, moving each negative own-group term to the right. -/
theorem group_foreign_cost_bound (own : S → I) (γ : I → S → ℝ) (τ : S → ℝ)
    (ξ : I → S → E) (hown : ∀ s, γ (own s) s = -τ s)
    (henergy : ∀ i, (∑ s, γ i s * ‖ξ i s‖ ^ 2) ≤ 0) :
    (∑ s, ∑ i : {i // i ≠ own s}, γ i s * ‖ξ i s‖ ^ 2) ≤
      ∑ s, τ s * ‖ξ (own s) s‖ ^ 2 := by
  have htotal : (∑ i, ∑ s, γ i s * ‖ξ i s‖ ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => henergy i
  rw [Finset.sum_comm] at htotal
  have heq : (∑ s, ∑ i, γ i s * ‖ξ i s‖ ^ 2) =
      (∑ s, ∑ i : {i // i ≠ own s}, γ i s * ‖ξ i s‖ ^ 2) -
        ∑ s, τ s * ‖ξ (own s) s‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [sum_eq_own_add_foreign (own s), hown]
    ring
  rw [heq] at htotal
  linarith

/-- The paper's 3Z lower mass estimate, including its exact constant. -/
theorem group_nonzero_mass (own : S → I) (γ : I → S → ℝ) (τ : S → ℝ)
    (ξ : I → S → E) (hτ : ∀ s, 1 / 2 ≤ τ s)
    (hforeign : ∀ s (i : {i // i ≠ own s}), 1 ≤ γ i s)
    (hcost : (∑ s, ∑ i : {i // i ≠ own s}, γ i s * ‖ξ i s‖ ^ 2) ≤
      ∑ s, τ s * ‖ξ (own s) s‖ ^ 2)
    (hmass : 1 / 4 ≤ ∑ i, ∑ s, ‖ξ i s‖ ^ 2) :
    1 / 12 ≤ ∑ s, τ s * ‖ξ (own s) s‖ ^ 2 := by
  have hown : (∑ s, ‖ξ (own s) s‖ ^ 2) ≤ 2 * (∑ s, τ s * ‖ξ (own s) s‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro s _
    nlinarith [mul_le_mul_of_nonneg_right (hτ s) (sq_nonneg ‖ξ (own s) s‖)]
  have hother : (∑ s, ∑ i : {i // i ≠ own s}, ‖ξ i s‖ ^ 2) ≤
      ∑ s, τ s * ‖ξ (own s) s‖ ^ 2 := by
    apply le_trans ?_ hcost
    apply Finset.sum_le_sum
    intro s _
    exact Finset.sum_le_sum fun i _ => by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hforeign s i) (sq_nonneg ‖ξ i s‖)
  have hsplit : (∑ i, ∑ s, ‖ξ i s‖ ^ 2) =
      (∑ s, ‖ξ (own s) s‖ ^ 2) + ∑ s, ∑ i : {i // i ≠ own s}, ‖ξ i s‖ ^ 2 := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => sum_eq_own_add_foreign (own s) _
  rw [hsplit] at hmass
  linarith

/-- Equation (penalty), with the local gain supplied by (telineq) and the global cost by (single). -/
theorem quantitative_group_penalty (own : S → I) (γ : I → S → ℝ) (τ dist : S → ℝ)
    (ξ : I → S → E) (hτ : ∀ s, 0 ≤ τ s) (M η : ℝ)
    (hcost : (∑ s, ∑ i : {i // i ≠ own s}, γ i s * ‖ξ i s‖ ^ 2) ≤
      ∑ s, τ s * ‖ξ (own s) s‖ ^ 2)
    (htel : ∀ s, (τ s + if dist s ≤ M then η else 0) *
      ‖∑ i : {i // i ≠ own s}, ξ i s‖ ^ 2 ≤
        ∑ i : {i // i ≠ own s}, γ i s * ‖ξ i s‖ ^ 2) :
    η * (∑ s ∈ Finset.univ.filter (fun s => dist s ≤ M),
      ‖(∑ i, ξ i s) - ξ (own s) s‖ ^ 2) ≤
      2 * Real.sqrt ((∑ s, τ s * ‖ξ (own s) s‖ ^ 2) *
        (∑ s, τ s * ‖∑ i, ξ i s‖ ^ 2)) := by
  have hsumξ (s : S) : (∑ i : {i // i ≠ own s}, ξ i s) = (∑ i, ξ i s) - ξ (own s) s := by
    rw [sum_eq_own_add_foreign (own s)]
    abel
  have hlocal := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => htel s)
  simp_rw [hsumξ, add_mul] at hlocal
  rw [Finset.sum_add_distrib] at hlocal
  have hgain : (∑ s, (if dist s ≤ M then η else 0) *
      ‖(∑ i, ξ i s) - ξ (own s) s‖ ^ 2) =
      η * (∑ s ∈ Finset.univ.filter (fun s => dist s ≤ M),
        ‖(∑ i, ξ i s) - ξ (own s) s‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  rw [hgain] at hlocal
  have hfirst : η * (∑ s ∈ Finset.univ.filter (fun s => dist s ≤ M),
      ‖(∑ i, ξ i s) - ξ (own s) s‖ ^ 2) ≤
      (∑ s, τ s * ‖ξ (own s) s‖ ^ 2) -
        (∑ s, τ s * ‖(∑ i, ξ i s) - ξ (own s) s‖ ^ 2) := by linarith
  exact hfirst.trans (penalty_upper_bound τ hτ (fun s => ξ (own s) s) (fun s => ∑ i, ξ i s))

end Proof
