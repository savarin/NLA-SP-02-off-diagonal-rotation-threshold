module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite disjoint interval reciprocal budgets; the strictness comes from an uncovered tail. -/

@[expose] public section

namespace Proof

/-- The reciprocal sum over finitely many disjoint windows on the right is strictly below a tail. -/
theorem reciprocal_windows_right {I : Type*}
    (l r : I → ℝ) (s : ℝ) (S : Finset I) (L : ℝ) (hL : s < L)
    (hl : ∀ i ∈ S, L ≤ l i) (hlen : ∀ i ∈ S, l i < r i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (∑ i ∈ S, (1 / (l i - s) - 1 / (r i - s))) < 1 / (L - s) := by
  classical
  induction S using Finset.strongInductionOn generalizing L with | _ S ih
  by_cases hS : S.Nonempty
  · obtain ⟨k, hk, hmin⟩ := S.exists_min_image l hS
    have hkL : s < l k := hL.trans_le (hl k hk)
    have hkr : s < r k := hkL.trans (hlen k hk)
    have hnext (i : I) (hi : i ∈ S.erase k) : r k ≤ l i := by
      have hiS := (Finset.mem_erase.mp hi).2
      have hne := (Finset.mem_erase.mp hi).1
      rcases hdisj k hk i hiS (Ne.symm hne) with h | h
      · exact h
      · have hmin' := hmin i hiS
        linarith [hlen i hiS]
    have htail := ih (S.erase k) (Finset.erase_ssubset hk) (r k) hkr hnext
      (fun i hi => hlen i (Finset.mem_erase.mp hi).2)
      (fun i hi j hj hij => hdisj i (Finset.mem_erase.mp hi).2 j (Finset.mem_erase.mp hj).2 hij)
    have hbound : 1 / (l k - s) ≤ 1 / (L - s) :=
      one_div_le_one_div_of_le (sub_pos.mpr hL) (sub_le_sub_right (hl k hk) s)
    rw [← Finset.add_sum_erase S _ hk]
    linarith
  · have hnil : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [hnil, Finset.sum_empty]
    exact one_div_pos.mpr (sub_pos.mpr hL)

/-- The corresponding finite strict budget on the left, obtained by reflection. -/
theorem reciprocal_windows_left {I : Type*}
    (l r : I → ℝ) (s : ℝ) (S : Finset I) (R : ℝ) (hR : R < s)
    (hr : ∀ i ∈ S, r i ≤ R) (hlen : ∀ i ∈ S, l i < r i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (∑ i ∈ S, (1 / (l i - s) - 1 / (r i - s))) < 1 / (s - R) := by
  classical
  have h := reciprocal_windows_right (fun i => -r i) (fun i => -l i) (-s) S (-R)
    (by linarith) (fun i hi => by linarith [hr i hi]) (fun i hi => by linarith [hlen i hi])
    (fun i hi j hj hij => by
      rcases hdisj i hi j hj hij with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith))
  have heq (i : I) (_hi : i ∈ S) : 1 / (-r i - -s) - 1 / (-l i - -s) =
      1 / (l i - s) - 1 / (r i - s) := by
    have h₀ : 1 / (-r i - -s) = -(1 / (r i - s)) := by
      calc
        1 / (-r i - -s) = 1 / (-(r i - s)) := congrArg (fun z : ℝ => 1 / z) (by ring)
        _ = -(1 / (r i - s)) := by simp only [one_div, inv_neg]
    have h₁ : 1 / (-l i - -s) = -(1 / (l i - s)) := by
      calc
        1 / (-l i - -s) = 1 / (-(l i - s)) := congrArg (fun z : ℝ => 1 / z) (by ring)
        _ = -(1 / (l i - s)) := by simp only [one_div, inv_neg]
    rw [h₀, h₁]
    ring
  have hsum : (∑ i ∈ S, (1 / (-r i - -s) - 1 / (-l i - -s))) =
      ∑ i ∈ S, (1 / (l i - s) - 1 / (r i - s)) := by
    exact Finset.sum_congr rfl fun i hi => heq i hi
  rw [hsum] at h
  simpa only [show -R - -s = s - R by ring] using h

/-- The window weight, in endpoint rather than center/half-width coordinates. -/
noncomputable def windowWeight (l r s : ℝ) : ℝ := (l - s) * (r - s) / (r - l)

/-- The reciprocal identity used in the manuscript's interval integral. -/
theorem inv_windowWeight (l r s : ℝ) (hl : l ≠ s) (hr : r ≠ s) :
    1 / windowWeight l r s = 1 / (l - s) - 1 / (r - s) := by
  unfold windowWeight
  field_simp [sub_ne_zero.mpr hl, sub_ne_zero.mpr hr] ; ring

/-- The positive own-window mass is the negative of its window weight. -/
noncomputable def windowMass (l r s : ℝ) : ℝ := (s - l) * (r - s) / (r - l)

theorem windowMass_pos {l r s : ℝ} (hl : l < s) (hr : s < r) : 0 < windowMass l r s := by
  exact div_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)) (sub_pos.mpr (hl.trans hr))

theorem inv_windowMass {l r s : ℝ} (hl : l < s) (hr : s < r) :
    1 / windowMass l r s = 1 / (s - l) + 1 / (r - s) := by
  unfold windowMass
  field_simp [(sub_pos.mpr hl).ne', (sub_pos.mpr hr).ne']
  ring

/-- Every foreign window has positive weight, since it lies wholly on one side. -/
theorem foreign_windowWeight_pos {I : Type*} (l r : I → ℝ) (k i : I)
    (s : ℝ) (hs : l k < s ∧ s < r k) (hlen : l i < r i)
    (hdisj : r k ≤ l i ∨ r i ≤ l k) : 0 < windowWeight (l i) (r i) s := by
  unfold windowWeight
  apply div_pos _ (sub_pos.mpr hlen)
  rcases hdisj with h | h
  · exact mul_pos (by linarith) (by linarith)
  · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

/-- Finitely many disjoint group windows leave a strict reciprocal loss around an interior point. -/
theorem reciprocal_windows_around {I : Type*} [Fintype I] [DecidableEq I]
    (l r : I → ℝ) (k : I) (s : ℝ) (hs : l k < s ∧ s < r k)
    (hlen : ∀ i, l i < r i)
    (hdisj : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (∑ i ∈ Finset.univ.erase k, 1 / windowWeight (l i) (r i) s) <
      1 / windowMass (l k) (r k) s := by
  classical
  let S := Finset.univ.erase k
  let T := S.filter (fun i => r k ≤ l i)
  let U := S.filter (fun i => ¬r k ≤ l i)
  have hright := reciprocal_windows_right l r s T (r k) hs.2
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun i _ => hlen i)
    (fun i _ j _ hij => hdisj i j hij)
  have hleftbound (i : I) (hi : i ∈ U) : r i ≤ l k := by
    have hiS := (Finset.mem_filter.mp hi).1
    have hne := (Finset.mem_erase.mp hiS).1
    exact (hdisj k i (Ne.symm hne)).resolve_left (Finset.mem_filter.mp hi).2
  have hleft := reciprocal_windows_left l r s U (l k) hs.1 hleftbound
    (fun i _ => hlen i) (fun i _ j _ hij => hdisj i j hij)
  have hsum : (∑ i ∈ S, (1 / (l i - s) - 1 / (r i - s))) =
      (∑ i ∈ T, (1 / (l i - s) - 1 / (r i - s))) +
      (∑ i ∈ U, (1 / (l i - s) - 1 / (r i - s))) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun i => r k ≤ l i) _).symm
  have hweights : (∑ i ∈ S, 1 / windowWeight (l i) (r i) s) =
      ∑ i ∈ S, (1 / (l i - s) - 1 / (r i - s)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    have hd := hdisj k i (Ne.symm hne)
    have hli : l i ≠ s := by rcases hd with h | h <;> linarith [hlen i]
    have hri : r i ≠ s := by rcases hd with h | h <;> linarith [hlen i]
    exact inv_windowWeight (l i) (r i) s hli hri
  change (∑ i ∈ S, 1 / windowWeight (l i) (r i) s) < _
  rw [hweights, hsum, inv_windowMass hs.1 hs.2]
  linarith

end Proof
