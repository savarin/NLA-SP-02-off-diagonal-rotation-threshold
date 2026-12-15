module

public import Proof.GroupCancellation
import Mathlib.Tactic

set_option linter.style.header false

/-! The open perturbed group bands and their disjointness. -/

@[expose] public section

namespace Proof

open scoped Classical

noncomputable def groupBand (S T : Finset ℝ) (g : SpectralGroup S T) : Set ℝ :=
  {t | |t - groupCenter S T g| < (groupParameters S T g).a}

theorem groupParameters_h (S T : Finset ℝ) (g : SpectralGroup S T) :
    (groupParameters S T g).h = groupHalfWidth S T g := rfl

theorem groupLeft_centered (S T : Finset ℝ) (g : SpectralGroup S T) :
    groupCenter S T g - (groupParameters S T g).H = groupLeft S T g := by
  dsimp [GroupParameters.H, groupParameters, GroupParameters.ofHalfWidth,
    groupCenter, groupHalfWidth, groupLeft]
  ring

theorem groupRight_centered (S T : Finset ℝ) (g : SpectralGroup S T) :
    groupCenter S T g + (groupParameters S T g).H = groupRight S T g := by
  dsimp [GroupParameters.H, groupParameters, GroupParameters.ofHalfWidth,
    groupCenter, groupHalfWidth, groupRight]
  ring

theorem groupBand_inside_window (S T : Finset ℝ) (g : SpectralGroup S T)
    (t : ℝ) (ht : t ∈ groupBand S T g) :
    groupLeft S T g < t ∧ t < groupRight S T g := by
  have ht' : |t - groupCenter S T g| < (groupParameters S T g).a := ht
  have h := abs_lt.mp ht'
  rw [← groupLeft_centered, ← groupRight_centered]
  have hgap := (groupParameters S T g).H_sub_a_ge_half
  constructor <;> linarith

theorem groupBand_unique (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (g k : SpectralGroup S T) (t : ℝ) (hg : t ∈ groupBand S T g)
    (hk : t ∈ groupBand S T k) : g = k := by
  by_contra hne
  have hg' := groupBand_inside_window S T g t hg
  have hk' := groupBand_inside_window S T k t hk
  rcases group_windows_disjoint S T hsep g k hne with h | h <;> linarith

/-- The perturbed group band is disjoint from the open half-neighborhood of σ. -/
theorem groupBand_away_sigma (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (g : SpectralGroup S T) (t : ℝ) (ht : t ∈ groupBand S T g) (s : ℝ) (hs : s ∈ S) :
    1 / 2 < |t - s| := by
  have hd := sigma_group_distance S T hsep g s hs
  have htri := abs_sub_le s t (groupCenter S T g)
  rw [abs_sub_comm s t] at htri
  have hg := (groupParameters S T g).H_sub_a_ge_half
  change (groupParameters S T g).h + 1 - (groupParameters S T g).a ≥ 1 / 2 at hg
  rw [groupParameters_h] at hg
  dsimp [groupBand] at ht
  linarith

/-- The old complementary eigenvalues satisfy precisely the interior/exterior alternatives. -/
theorem group_complement_distance (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (g : SpectralGroup S T) (t : ℝ) (ht : t ∈ T) :
    |groupCenter S T g - t| ≤ (groupParameters S T g).h ∨
      (groupParameters S T g).h + 2 ≤ |groupCenter S T g - t| := by
  rw [groupParameters_h, abs_sub_comm]
  by_cases heq : gapSignature S t = g.val
  · exact Or.inl (own_group_distance S T g t (Finset.mem_filter.mpr ⟨ht, heq⟩))
  · exact Or.inr (foreign_group_distance S T hsep g t ht heq)

end Proof
