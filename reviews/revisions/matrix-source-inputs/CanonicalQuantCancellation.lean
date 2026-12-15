module

public import Proof.UniformWindowBudget
import Mathlib.Tactic

set_option linter.style.header false

/-! Lemma (tel) for the actual canonical spectral groups, following the paper. -/

@[expose] public section

namespace Proof

open scoped Classical

/-- Zero gain on a right-hand canonical window forces the short, close-window alternative. -/
theorem canonical_gain_zero_right (S T : Finset ℝ) (g : SpectralGroup S T) (s : ℝ)
    (hnear : 1 ≤ groupLeft S T g - s)
    (he : (groupParameters S T g).exteriorGain (groupCenter S T g - s) = 0) :
    groupRight S T g - groupLeft S T g < 4 ∧ groupLeft S T g - s < 2 := by
  have hl := groupLeft_centered S T g
  have hr := groupRight_centered S T g
  have hpos := (groupParameters S T g).H_pos
  have habs : |groupCenter S T g - s| = groupCenter S T g - s := abs_of_pos (by linarith)
  have h := exteriorGain_zero_short (groupParameters S T g) (groupCenter S T g) s
    (by rw [habs]; linarith) he
  rw [habs] at h
  constructor <;> linarith

theorem canonical_gain_zero_left (S T : Finset ℝ) (g : SpectralGroup S T) (s : ℝ)
    (hnear : 1 ≤ s - groupRight S T g)
    (he : (groupParameters S T g).exteriorGain (groupCenter S T g - s) = 0) :
    groupRight S T g - groupLeft S T g < 4 ∧ s - groupRight S T g < 2 := by
  have hl := groupLeft_centered S T g
  have hr := groupRight_centered S T g
  have hpos := (groupParameters S T g).H_pos
  have habs : |groupCenter S T g - s| = -(groupCenter S T g - s) := abs_of_neg (by linarith)
  have h := exteriorGain_zero_short (groupParameters S T g) (groupCenter S T g) s
    (by rw [habs]; linarith) he
  rw [habs] at h
  constructor <;> linarith

/-- The paper's (telineq), with one constant η_M for all dimensions and group configurations. -/
theorem canonical_quantitative_cancellation {E : Type*} [NormedAddCommGroup E]
    (S T : Finset ℝ) (hS : S.Nonempty)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (k : SpectralGroup S T) (s : ℝ) (hs : s ∈ groupFiber S T k)
    (M : ℝ) (hM : 1 ≤ M) (ξ : {i : SpectralGroup S T // i ≠ k} → E) :
    (windowMass (groupLeft S T k) (groupRight S T k) s +
      if oldDistance S s ≤ M then telEta M else 0) * ‖∑ i, ξ i‖ ^ 2 ≤
      ∑ i : {i : SpectralGroup S T // i ≠ k},
        (windowWeight (groupLeft S T i) (groupRight S T i) s +
          (groupParameters S T i).exteriorGain (groupCenter S T i - s)) * ‖ξ i‖ ^ 2 := by
  classical
  letI : DecidableEq (SpectralGroup S T) := Classical.decEq _
  let l := groupLeft S T
  let r := groupRight S T
  let e (i : SpectralGroup S T) := (groupParameters S T i).exteriorGain (groupCenter S T i - s)
  have hb := groupFiber_bounds S T k s hs
  have hown : 1 ≤ s - l k ∧ 1 ≤ r k - s := by
    dsimp [l, r, groupLeft, groupRight]
    constructor <;> linarith
  have hlen (i : SpectralGroup S T) : 2 ≤ r i - l i := by
    dsimp [l, r, groupLeft, groupRight]
    linarith [groupLo_le_hi S T i]
  have hdisj := group_windows_disjoint S T hsep
  have he (i : SpectralGroup S T) (_hi : i ≠ k) : e i = 0 ∨ e i = 1 / 225 := by
    dsimp [e, GroupParameters.exteriorGain]
    split_ifs <;> simp
  have hw (i : {i : SpectralGroup S T // i ≠ k}) :
      0 < windowWeight (l i) (r i) s := by
    exact foreign_windowWeight_pos l r k i s
      ⟨by linarith [hown.1], by linarith [hown.2]⟩ (by linarith [hlen i])
      (hdisj k i (Ne.symm i.property))
  have hwe (i : {i : SpectralGroup S T // i ≠ k}) : 0 < windowWeight (l i) (r i) s + e i := by
    have hpos := (groupParameters S T i).exteriorGain_nonneg (groupCenter S T i - s)
    linarith [hw i]
  by_cases hnear : oldDistance S s ≤ M
  · simp only [hnear, ite_true]
    refine uniform_window_cancellation (I := SpectralGroup S T) (E := E) l r e k s M hM hown
      ((own_endpoint_le_oldDistance S T hS hsep k s hs).trans hnear) hlen hdisj he ?_ ?_ ξ
    · intro i _ hir hei
      exact canonical_gain_zero_right S T i s (by linarith [hown.2]) hei
    · intro i _ hil hei
      exact canonical_gain_zero_left S T i s (by linarith [hown.1]) hei
  · simp only [hnear, ite_false, add_zero]
    apply weighted_cancellation_of_reciprocal _ hwe ξ _ (windowMass_pos
      (by linarith [hown.1]) (by linarith [hown.2]))
    have hrecip := reciprocal_windows_around l r k s
      ⟨by linarith [hown.1], by linarith [hown.2]⟩
      (fun i => by linarith [hlen i]) hdisj
    apply le_trans ?_ hrecip.le
    rw [sum_ne_eq_sum_erase k (fun i => 1 / (windowWeight (l i) (r i) s + e i))]
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≠ k := (Finset.mem_erase.mp hi).1
    exact one_div_le_one_div_of_le (hw ⟨i, hi'⟩)
      (by have h := (groupParameters S T i).exteriorGain_nonneg (groupCenter S T i - s); linarith)

end Proof
