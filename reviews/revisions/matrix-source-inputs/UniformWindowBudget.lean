module

public import Proof.UniformReciprocal
public import Proof.GroupCancellation
public import Proof.WindowGeometry
public import Proof.SingleGroupGain
import Mathlib.Tactic

set_option linter.style.header false

/-! Lemma (tel): combine the one-sided loss with the opposite tail and weighted Cauchy–Schwarz. -/

@[expose] public section

namespace Proof

open scoped Classical

variable {I : Type*} [Fintype I]

theorem windowWeight_reflect (l r s : ℝ) :
    windowWeight (-r) (-l) (-s) = windowWeight l r s := by
  unfold windowWeight
  congr 1 <;> ring

/-- A short zero-gain window must be within two of the tested old point. -/
theorem exteriorGain_zero_short (g : GroupParameters) (c s : ℝ)
    (hfar : g.H + 1 ≤ |c - s|) (he : g.exteriorGain (c - s) = 0) :
    2 * g.H < 4 ∧ |c - s| - g.H < 2 := by
  have hbase : g.h + 2 ≤ |c - s| := by dsimp [GroupParameters.H] at hfar; linarith
  have hnot : ¬(6 ≤ g.L ^ 2 ∨ g.h + 3 ≤ |c - s|) := by
    intro h
    have hcond := And.intro hbase h
    simp only [GroupParameters.exteriorGain, hcond, ite_true] at he
    norm_num at he
  have hL : g.L ^ 2 < 6 := lt_of_not_ge (fun h => hnot (Or.inl h))
  have hclose : |c - s| < g.h + 3 := lt_of_not_ge (fun h => hnot (Or.inr h))
  dsimp [GroupParameters.H, GroupParameters.L] at *
  constructor <;> nlinarith [g.h_nonneg]

/-- The uniform reciprocal budget around one own window; κ is independent of cardinality. -/
theorem reciprocal_around_uniform_loss (l r e : I → ℝ) (k : I) (s M : ℝ) (hM : 1 ≤ M)
    (hown : 1 ≤ s - l k ∧ 1 ≤ r k - s) (hneardist : min (s - l k) (r k - s) ≤ M)
    (hlen : ∀ i, 2 ≤ r i - l i)
    (hdisj : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (he : ∀ i, i ≠ k → e i = 0 ∨ e i = 1 / 225)
    (hzeroR : ∀ i, i ≠ k → r k ≤ l i → e i = 0 → r i - l i < 4 ∧ l i - s < 2)
    (hzeroL : ∀ i, i ≠ k → r i ≤ l k → e i = 0 → r i - l i < 4 ∧ s - r i < 2) :
    (∑ i ∈ Finset.univ.erase k, 1 / (windowWeight (l i) (r i) s + e i)) ≤
      1 / windowMass (l k) (r k) s - telKappa M := by
  classical
  let S := Finset.univ.erase k
  let R := S.filter (fun i => r k ≤ l i)
  let L := S.filter (fun i => ¬r k ≤ l i)
  have hRmem (i : I) (hi : i ∈ R) : i ≠ k ∧ r k ≤ l i := by
    exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1, (Finset.mem_filter.mp hi).2⟩
  have hLmem (i : I) (hi : i ∈ L) : i ≠ k ∧ r i ≤ l k := by
    have hne := (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).1
    exact ⟨hne, (hdisj k i (Ne.symm hne)).resolve_left (Finset.mem_filter.mp hi).2⟩
  have hlen' (i : I) : l i < r i := by linarith [hlen i]
  have hepos (i : I) (hi : i ≠ k) : 0 ≤ e i := by rcases he i hi with h | h <;> rw [h] <;> norm_num
  have hRweak := reciprocal_cost_le_right_tail l r e s R (r k) (by linarith [hown.2])
    (fun i hi => (hRmem i hi).2) (fun i _ => hlen' i)
    (fun i hi => hepos i (hRmem i hi).1) (fun i _ j _ hij => hdisj i j hij)
  have hLweak := reciprocal_cost_le_right_tail (fun i => -r i) (fun i => -l i) e (-s) L (-l k)
    (by linarith [hown.1]) (fun i hi => by linarith [(hLmem i hi).2])
    (fun i _ => by linarith [hlen' i]) (fun i hi => hepos i (hLmem i hi).1)
    (fun i _ j _ hij => by
      rcases hdisj i j hij with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith))
  simp only [windowWeight_reflect, show -l k - -s = s - l k by ring] at hLweak
  have hsplit : (∑ i ∈ S, 1 / (windowWeight (l i) (r i) s + e i)) =
      (∑ i ∈ R, 1 / (windowWeight (l i) (r i) s + e i)) +
        ∑ i ∈ L, 1 / (windowWeight (l i) (r i) s + e i) :=
    (Finset.sum_filter_add_sum_filter_not S (fun i => r k ≤ l i) _).symm
  rw [inv_windowMass (by linarith [hown.1]) (by linarith [hown.2])]
  change (∑ i ∈ S, _) ≤ _
  rw [hsplit]
  rcases min_le_iff.mp hneardist with hnear | hnear
  · have hLstrong := reciprocal_right_uniform_loss (fun i => -r i) (fun i => -l i) e (-s) L
      (-l k) M hM (by linarith [hown.1]) (by linarith)
      (fun i hi => by linarith [(hLmem i hi).2]) (fun i _ => by linarith [hlen i])
      (fun i hi => he i (hLmem i hi).1)
      (fun i hi hei => by
        have h := hzeroL i (hLmem i hi).1 (hLmem i hi).2 hei
        constructor <;> linarith)
      (fun i _ j _ hij => by
        rcases hdisj i j hij with h | h
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith))
    simp only [windowWeight_reflect, show -l k - -s = s - l k by ring] at hLstrong
    linarith
  · have hRstrong := reciprocal_right_uniform_loss l r e s R (r k) M hM hown.2 hnear
      (fun i hi => (hRmem i hi).2) (fun i _ => hlen i) (fun i hi => he i (hRmem i hi).1)
      (fun i hi hei => hzeroR i (hRmem i hi).1 (hRmem i hi).2 hei)
      (fun i _ j _ hij => hdisj i j hij)
    linarith

/-- Equation (telineq) near σ, with η=κ/4 depending only on M. -/
theorem uniform_window_cancellation {E : Type*} [NormedAddCommGroup E]
    (l r e : I → ℝ) (k : I) (s M : ℝ) (hM : 1 ≤ M)
    (hown : 1 ≤ s - l k ∧ 1 ≤ r k - s) (hneardist : min (s - l k) (r k - s) ≤ M)
    (hlen : ∀ i, 2 ≤ r i - l i)
    (hdisj : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (he : ∀ i, i ≠ k → e i = 0 ∨ e i = 1 / 225)
    (hzeroR : ∀ i, i ≠ k → r k ≤ l i → e i = 0 → r i - l i < 4 ∧ l i - s < 2)
    (hzeroL : ∀ i, i ≠ k → r i ≤ l k → e i = 0 → r i - l i < 4 ∧ s - r i < 2)
    (ξ : {i // i ≠ k} → E) :
    (windowMass (l k) (r k) s + telEta M) * ‖∑ i, ξ i‖ ^ 2 ≤
      ∑ i : {i // i ≠ k}, (windowWeight (l i) (r i) s + e i) * ‖ξ i‖ ^ 2 := by
  apply weighted_cancellation_from_deficit
  · intro i
    have hw := foreign_windowWeight_pos l r k i s
      ⟨by linarith [hown.1], by linarith [hown.2]⟩ (by linarith [hlen i])
      (hdisj k i (Ne.symm i.property))
    have he' : 0 ≤ e i := by rcases he i i.property with h | h <;> rw [h] <;> norm_num
    linarith
  · exact (windowMass_bounds _ _ _ hown.1 hown.2).1
  · exact telKappa_pos M hM
  · rw [sum_ne_eq_sum_erase k (fun i => 1 / (windowWeight (l i) (r i) s + e i))]
    exact reciprocal_around_uniform_loss l r e k s M hM hown hneardist hlen hdisj he hzeroR hzeroL

end Proof
