module

public import Proof.FiniteCancellation
public import Proof.IntervalReciprocal
public import Proof.SpectralGroups
import Mathlib.Tactic

set_option linter.style.header false

/-! The complete finite cancellation step for the canonical spectral group windows. -/

@[expose] public section

namespace Proof

open scoped Classical

variable {I S E : Type*} [Fintype I] [Fintype S] [NormedAddCommGroup E]

/-- A fixed finite enumeration makes foreign-group sums independent of inferred decidability. -/
noncomputable instance (priority := 2001) foreignIndexFintype (k : I) :
    Fintype {i : I // i ≠ k} := Fintype.ofFinite _

/-- Rewrite the foreign-group subtype sum as an erased finite sum. -/
theorem sum_ne_eq_sum_erase {M : Type*} [AddCommMonoid M] (k : I) (f : I → M) :
    (∑ i : {i // i ≠ k}, f i) = ∑ i ∈ Finset.univ.erase k, f i := by
  classical
  symm
  exact Finset.sum_subtype _ (by simp [ne_comm]) f

theorem sum_eq_own_add_foreign {M : Type*} [AddCommMonoid M] (k : I) (f : I → M) :
    (∑ i, f i) = f k + ∑ i : {i // i ≠ k}, f i := by
  classical
  rw [sum_ne_eq_sum_erase]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm

/-- The finite one-group energies exclude complete cancellation of every old row. -/
theorem window_cancellation_zero (l r : I → ℝ) (s : S → ℝ) (own : S → I)
    (hlen : ∀ i, l i < r i)
    (hdisj : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (hown : ∀ t, l (own t) < s t ∧ s t < r (own t))
    (ξ : I → S → E) (hsum : ∀ t, (∑ i, ξ i t) = 0)
    (henergy : ∀ i, (∑ t, windowWeight (l i) (r i) (s t) * ‖ξ i t‖ ^ 2) ≤ 0) :
    ∀ i t, ξ i t = 0 := by
  classical
  let J (t : S) := {i : I // i ≠ own t}
  let w (t : S) (i : J t) := windowWeight (l i) (r i) (s t)
  let τ (t : S) := windowMass (l (own t)) (r (own t)) (s t)
  have hw (t : S) (i : J t) : 0 < w t i :=
    foreign_windowWeight_pos l r (own t) i (s t) (hown t) (hlen i)
      (hdisj (own t) i (Ne.symm i.property))
  have hτ (t : S) : 0 < τ t := windowMass_pos (hown t).1 (hown t).2
  have hrecip (t : S) : (∑ i : J t, 1 / w t i) < 1 / τ t := by
    dsimp [J, w, τ]
    rw [sum_ne_eq_sum_erase (own t) (fun i => 1 / windowWeight (l i) (r i) (s t))]
    exact reciprocal_windows_around l r (own t) (s t) (hown t) hlen hdisj
  have hforeign (t : S) : (∑ i : J t, ξ i t) = -ξ (own t) t := by
    have h := hsum t
    rw [sum_eq_own_add_foreign (own t)] at h
    exact eq_neg_of_add_eq_zero_right h
  have hownweight (t : S) : windowWeight (l (own t)) (r (own t)) (s t) = -τ t := by
    dsimp [windowWeight, τ, windowMass]
    ring
  have hcost : (∑ t, ∑ i : J t, w t i * ‖ξ i t‖ ^ 2) ≤ ∑ t, τ t * ‖ξ (own t) t‖ ^ 2 := by
    have htotal : (∑ i, ∑ t, windowWeight (l i) (r i) (s t) * ‖ξ i t‖ ^ 2) ≤ 0 :=
      Finset.sum_nonpos fun i _ => henergy i
    rw [Finset.sum_comm] at htotal
    have heq : (∑ t, ∑ i, windowWeight (l i) (r i) (s t) * ‖ξ i t‖ ^ 2) =
        (∑ t, ∑ i : J t, w t i * ‖ξ i t‖ ^ 2) - ∑ t, τ t * ‖ξ (own t) t‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rw [sum_eq_own_add_foreign (own t), hownweight]
      dsimp [w, J]
      ring
    rw [heq] at htotal
    linarith
  have hz := finite_cancellation_zero w hw τ hτ (fun t i => ξ i t) (fun t => ξ (own t) t)
    hforeign hrecip hcost
  intro i t
  by_cases hi : i = own t
  · simpa [hi] using hz.1 t
  · exact hz.2 t ⟨i, hi⟩

noncomputable def groupLeft (S T : Finset ℝ) (g : SpectralGroup S T) : ℝ :=
  groupLo S T g - 1
noncomputable def groupRight (S T : Finset ℝ) (g : SpectralGroup S T) : ℝ :=
  groupHi S T g + 1

theorem group_window_length (S T : Finset ℝ) (g : SpectralGroup S T) :
    groupLeft S T g < groupRight S T g := by
  dsimp [groupLeft, groupRight]
  linarith [groupLo_le_hi S T g]

theorem group_windows_disjoint (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g k : SpectralGroup S T) (hne : g ≠ k) :
    groupRight S T g ≤ groupLeft S T k ∨ groupRight S T k ≤ groupLeft S T g := by
  rcases group_hulls_separated S T hsep g k hne with h | h
  · exact Or.inl (by dsimp [groupLeft, groupRight]; linarith)
  · exact Or.inr (by dsimp [groupLeft, groupRight]; linarith)

theorem group_point_inside_window (S T : Finset ℝ) (t : T) :
    groupLeft S T (groupOf S T t t.property) < t ∧
      (t : ℝ) < groupRight S T (groupOf S T t t.property) := by
  have h := groupFiber_bounds S T _ t (groupOf_mem S T t t.property)
  dsimp [groupLeft, groupRight]
  constructor <;> linarith

/-- Section 5 for the actual canonical groups, using only the finite strict reciprocal loss. -/
theorem canonical_group_cancellation_zero (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (ξ : SpectralGroup S T → T → E) (hsum : ∀ t, (∑ g, ξ g t) = 0)
    (henergy : ∀ g, (∑ t : T,
      windowWeight (groupLeft S T g) (groupRight S T g) t * ‖ξ g t‖ ^ 2) ≤ 0) :
    ∀ g t, ξ g t = 0 := by
  classical
  exact window_cancellation_zero (groupLeft S T) (groupRight S T) (fun t : T => (t : ℝ))
    (fun t => groupOf S T t t.property) (group_window_length S T)
    (group_windows_disjoint S T hsep) (group_point_inside_window S T) ξ hsum henergy

end Proof
