module

public import Proof.IntervalReciprocal
public import Proof.WeightedCancellation
import Mathlib.Tactic

set_option linter.style.header false

/-! Lemma (tel): quantitative reciprocal losses, using the paper's first/next-window argument. -/

@[expose] public section

namespace Proof

open scoped Classical

noncomputable def telD (M : ℝ) : ℝ := M + 6 + (M + 6) ^ 2 / 2
noncomputable def telKappa (M : ℝ) : ℝ :=
  min (1 / (M + 5) - 1 / (M + 6)) (1 / (225 * telD M * (telD M + 1)))
noncomputable def telEta (M : ℝ) : ℝ := telKappa M / 4

theorem telD_pos (M : ℝ) (hM : 1 ≤ M) : 0 < telD M := by unfold telD; positivity

theorem telKappa_pos (M : ℝ) (hM : 1 ≤ M) : 0 < telKappa M := by
  apply lt_min
  · apply sub_pos.mpr
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · have hd := telD_pos M hM
    positivity

theorem reciprocal_gap_identity (t : ℝ) (ht : 0 < t) :
    1 / t - 1 / (t + 1) = 1 / (t * (t + 1)) := by
  field_simp [ht.ne', (show 0 < t + 1 by linarith).ne'] <;> ring

theorem telKappa_le_gap (M t : ℝ) (hM : 1 ≤ M) (ht : 0 < t) (htM : t ≤ M + 5) :
    telKappa M ≤ 1 / t - 1 / (t + 1) := by
  apply (min_le_left _ _).trans
  rw [show M + 6 = (M + 5) + 1 by ring,
    reciprocal_gap_identity _ (by linarith), reciprocal_gap_identity t ht]
  apply one_div_le_one_div_of_le (mul_pos ht (by linarith))
  exact mul_le_mul htM (by linarith) (by linarith) (by linarith)

theorem reciprocal_weight_drop (w D : ℝ) (hw : 0 < w) (hwD : w ≤ D) :
    1 / (225 * D * (D + 1)) ≤ 1 / w - 1 / (w + 1 / 225) := by
  have hD : 0 < D := hw.trans_le hwD
  have hden : w * (w + 1 / 225) ≤ D * (D + 1) :=
    mul_le_mul hwD (by linarith) (by linarith) hD.le
  have hi := one_div_le_one_div_of_le (mul_pos hw (by linarith)) hden
  have hm := mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 1 / 225)
  convert hm using 1
  · field_simp <;> ring
  · field_simp [hw.ne', (show 0 < w + 1 / 225 by linarith).ne'] <;> ring

theorem windowWeight_upper (l r s N : ℝ) (hlen : 2 ≤ r - l)
    (hu : 0 ≤ l - s) (huN : l - s ≤ N) : windowWeight l r s ≤ N + N ^ 2 / 2 := by
  unfold windowWeight
  apply (div_le_iff₀ (by linarith : 0 < r - l)).mpr
  have h₀ := mul_nonneg (show 0 ≤ N - (l - s) by linarith) (show 0 ≤ r - l by linarith)
  have h₁ := pow_le_pow_left₀ hu huN 2
  have h₂ := mul_nonneg (sq_nonneg N) (show 0 ≤ r - l - 2 by linarith)
  nlinarith

theorem reciprocal_cost_le_right_tail {I : Type*} (l r e : I → ℝ) (s : ℝ) (S : Finset I)
    (L : ℝ) (hL : s < L) (hl : ∀ i ∈ S, L ≤ l i) (hlen : ∀ i ∈ S, l i < r i)
    (he : ∀ i ∈ S, 0 ≤ e i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (∑ i ∈ S, 1 / (windowWeight (l i) (r i) s + e i)) ≤ 1 / (L - s) := by
  have hpoint (i : I) (hi : i ∈ S) :
      1 / (windowWeight (l i) (r i) s + e i) ≤ 1 / (l i - s) - 1 / (r i - s) := by
    have hli : s < l i := hL.trans_le (hl i hi)
    have hri : s < r i := hli.trans (hlen i hi)
    rw [← inv_windowWeight _ _ _ (ne_of_gt hli) (ne_of_gt hri)]
    apply one_div_le_one_div_of_le
    · exact div_pos (mul_pos (sub_pos.mpr hli) (sub_pos.mpr hri)) (sub_pos.mpr (hlen i hi))
    · linarith [he i hi]
  exact (Finset.sum_le_sum hpoint).trans
    (reciprocal_windows_right l r s S L hL hl hlen hdisj).le

/-- One improved window near s already supplies the uniform reciprocal loss. -/
theorem reciprocal_right_marked {I : Type*} (l r e : I → ℝ) (s : ℝ) (S : Finset I)
    (L : ℝ) (hL : s < L) (hl : ∀ i ∈ S, L ≤ l i) (hlen : ∀ i ∈ S, l i < r i)
    (he : ∀ i ∈ S, 0 ≤ e i)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (k : I) (hk : k ∈ S) (hek : e k = 1 / 225) (D κ : ℝ)
    (hwD : windowWeight (l k) (r k) s ≤ D) (hκ : κ ≤ 1 / (225 * D * (D + 1))) :
    (∑ i ∈ S, 1 / (windowWeight (l i) (r i) s + e i)) ≤ 1 / (L - s) - κ := by
  classical
  let w (i : I) := windowWeight (l i) (r i) s
  have hw (i : I) (hi : i ∈ S) : 0 < w i := by
    have hli := hL.trans_le (hl i hi)
    exact div_pos (mul_pos (sub_pos.mpr hli) (sub_pos.mpr (hli.trans (hlen i hi))))
      (sub_pos.mpr (hlen i hi))
  have hd : κ ≤ 1 / w k - 1 / (w k + e k) := by
    rw [hek]
    exact hκ.trans (reciprocal_weight_drop (w k) D (hw k hk) hwD)
  have hpoint (i : I) (hi : i ∈ S) : 1 / (w i + e i) ≤ 1 / w i - if i = k then κ else 0 := by
    by_cases hik : i = k
    · subst i
      simp only [ite_true]
      linarith
    · simp only [hik, ite_false, sub_zero]
      exact one_div_le_one_div_of_le (hw i hi) (by linarith [he i hi])
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib] at hsum
  simp only [Finset.sum_ite_eq', hk, ite_true] at hsum
  have hbase : (∑ i ∈ S, 1 / w i) ≤ 1 / (L - s) := by
    simpa only [add_zero] using reciprocal_cost_le_right_tail l r (fun _ => 0) s S L hL hl hlen
      (fun _ _ => le_rfl) hdisj
  linarith

/-- The first window, then at most one further window, gives the paper's uniform one-sided loss. -/
theorem reciprocal_right_uniform_loss {I : Type*} (l r e : I → ℝ) (s : ℝ) (S : Finset I)
    (R M : ℝ) (hM : 1 ≤ M) (ht : 1 ≤ R - s) (htM : R - s ≤ M)
    (hl : ∀ i ∈ S, R ≤ l i) (hlen : ∀ i ∈ S, 2 ≤ r i - l i)
    (he : ∀ i ∈ S, e i = 0 ∨ e i = 1 / 225)
    (hzero : ∀ i ∈ S, e i = 0 → r i - l i < 4 ∧ l i - s < 2)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (∑ i ∈ S, 1 / (windowWeight (l i) (r i) s + e i)) ≤
      1 / (R - s) - telKappa M := by
  classical
  have hlen' (i : I) (hi : i ∈ S) : l i < r i := by linarith [hlen i hi]
  have he' (i : I) (hi : i ∈ S) : 0 ≤ e i := by rcases he i hi with h | h <;> rw [h] <;> norm_num
  have hR : s < R := by linarith
  have hmark (k : I) (hk : k ∈ S) (hek : e k = 1 / 225) (hnear : l k - s ≤ M + 6) :
      (∑ i ∈ S, 1 / (windowWeight (l i) (r i) s + e i)) ≤ 1 / (R - s) - telKappa M := by
    apply reciprocal_right_marked l r e s S R hR hl hlen' he' hdisj k hk hek (telD M) (telKappa M)
    · exact windowWeight_upper _ _ _ _ (hlen k hk) (by linarith [hl k hk]) hnear
    · exact min_le_right _ _
  by_cases hclose : ∃ i ∈ S, l i < R + 1
  · obtain ⟨i, hi, hiclose⟩ := hclose
    obtain ⟨k, hk, hmin⟩ := S.exists_min_image l ⟨i, hi⟩
    have hknear : l k < R + 1 := (hmin i hi).trans_lt hiclose
    have hnext (j : I) (hj : j ∈ S.erase k) : r k ≤ l j := by
      have hjS := (Finset.mem_erase.mp hj).2
      have hne := (Finset.mem_erase.mp hj).1
      rcases hdisj k hk j hjS (Ne.symm hne) with h | h
      · exact h
      · linarith [hmin j hjS, hlen j hjS]
    rcases he k hk with hek | hek
    · have hkshort := (hzero k hk hek).1
      by_cases hclose' : ∃ j ∈ S.erase k, l j < r k + 1
      · obtain ⟨j, hj, hjclose⟩ := hclose'
        have hjS := (Finset.mem_erase.mp hj).2
        have hje : e j = 1 / 225 := by
          rcases he j hjS with hj0 | hj1
          · have hnear := (hzero j hjS hj0).2
            linarith [hnext j hj, hl k hk, hlen k hk]
          · exact hj1
        exact hmark j hjS hje (by linarith)
      · have htail := reciprocal_cost_le_right_tail l r e s (S.erase k) (r k + 1)
          (by linarith [hl k hk, hlen k hk])
          (fun j hj => le_of_not_gt (fun h => hclose' ⟨j, hj, h⟩))
          (fun j hj => hlen' j (Finset.mem_erase.mp hj).2)
          (fun j hj => he' j (Finset.mem_erase.mp hj).2)
          (fun j hj m hm hne => hdisj j (Finset.mem_erase.mp hj).2 m (Finset.mem_erase.mp hm).2 hne)
        have hli : s < l k := hR.trans_le (hl k hk)
        have hri : s < r k := hli.trans (hlen' k hk)
        have hgap := telKappa_le_gap M (r k - s) hM (sub_pos.mpr hri) (by linarith)
        have hstart : 1 / (l k - s) ≤ 1 / (R - s) :=
          one_div_le_one_div_of_le (sub_pos.mpr hR) (by linarith [hl k hk])
        rw [← Finset.add_sum_erase S _ hk, hek, add_zero,
          inv_windowWeight _ _ _ (ne_of_gt hli) (ne_of_gt hri)]
        have heq : r k + 1 - s = (r k - s) + 1 := by ring
        rw [heq] at htail
        linarith
    · exact hmark k hk hek (by linarith)
  · have htail := reciprocal_cost_le_right_tail l r e s S (R + 1) (by linarith)
      (fun i hi => le_of_not_gt (fun h => hclose ⟨i, hi, h⟩)) hlen' he' hdisj
    have hgap := telKappa_le_gap M (R - s) hM (by linarith) (by linarith)
    have heq : R + 1 - s = (R - s) + 1 := by ring
    rw [heq] at htail
    linarith

/-- A deficit κ and τ≥1/2 yield the paper's gain η=κ/4 after weighted Cauchy–Schwarz. -/
theorem weighted_cancellation_from_deficit {I E : Type*} [Fintype I] [NormedAddCommGroup E]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (ξ : I → E) (τ κ : ℝ)
    (hτ : 1 / 2 ≤ τ) (hκ : 0 < κ) (hdef : (∑ i, 1 / w i) ≤ 1 / τ - κ) :
    (τ + κ / 4) * ‖∑ i, ξ i‖ ^ 2 ≤ ∑ i, w i * ‖ξ i‖ ^ 2 := by
  have hτ0 : 0 < τ := by linarith
  have hS : 0 ≤ ∑ i, 1 / w i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (hw i)).le
  apply weighted_cancellation_of_reciprocal w hw ξ _ (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < τ + κ / 4)).mpr
  have hbig := mul_le_mul_of_nonneg_right hdef (show 0 ≤ τ + κ * τ ^ 2 by positivity)
  have hid : (1 / τ - κ) * (τ + κ * τ ^ 2) = 1 - κ ^ 2 * τ ^ 2 := by
    field_simp [hτ0.ne'] <;> ring
  rw [hid] at hbig
  have hgain : κ / 4 ≤ κ * τ ^ 2 := by
    have hsquare : (1 / 4 : ℝ) ≤ τ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsquare hκ.le]
  have hsmall := mul_le_mul_of_nonneg_left (show τ + κ / 4 ≤ τ + κ * τ ^ 2 by linarith) hS
  nlinarith [sq_nonneg κ, sq_nonneg τ, mul_nonneg (sq_nonneg κ) (sq_nonneg τ)]

end Proof
