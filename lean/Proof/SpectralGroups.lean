module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Proof.GroupParameters
import Mathlib.Tactic

set_option linter.style.header false

/-! Canonical finite groups: two τ-points are grouped when the same σ-points lie to their left. -/

@[expose] public section

namespace Proof

open scoped Classical

noncomputable def gapSignature (S : Finset ℝ) (t : ℝ) : Finset ℝ := S.filter (fun s => s < t)

abbrev SpectralGroup (S T : Finset ℝ) := ↥(T.image (gapSignature S))

noncomputable def groupFiber (S T : Finset ℝ) (g : SpectralGroup S T) : Finset ℝ :=
  T.filter (fun t => gapSignature S t = g.val)

theorem groupFiber_nonempty (S T : Finset ℝ) (g : SpectralGroup S T) :
    (groupFiber S T g).Nonempty := by
  obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp g.property
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, heq⟩⟩

noncomputable def groupLo (S T : Finset ℝ) (g : SpectralGroup S T) : ℝ :=
  (groupFiber S T g).min' (groupFiber_nonempty S T g)
noncomputable def groupHi (S T : Finset ℝ) (g : SpectralGroup S T) : ℝ :=
  (groupFiber S T g).max' (groupFiber_nonempty S T g)

theorem groupLo_mem (S T : Finset ℝ) (g : SpectralGroup S T) :
    groupLo S T g ∈ groupFiber S T g := Finset.min'_mem _ _
theorem groupHi_mem (S T : Finset ℝ) (g : SpectralGroup S T) :
    groupHi S T g ∈ groupFiber S T g := Finset.max'_mem _ _

theorem groupLo_le_hi (S T : Finset ℝ) (g : SpectralGroup S T) :
    groupLo S T g ≤ groupHi S T g := Finset.min'_le _ _ (groupHi_mem S T g)

theorem groupLo_signature (S T : Finset ℝ) (g : SpectralGroup S T) :
    gapSignature S (groupLo S T g) = g.val := (Finset.mem_filter.mp (groupLo_mem S T g)).2

theorem groupHi_signature (S T : Finset ℝ) (g : SpectralGroup S T) :
    gapSignature S (groupHi S T g) = g.val := (Finset.mem_filter.mp (groupHi_mem S T g)).2

noncomputable def groupOf (S T : Finset ℝ) (t : ℝ) (ht : t ∈ T) : SpectralGroup S T :=
  ⟨gapSignature S t, Finset.mem_image_of_mem _ ht⟩

theorem groupOf_mem (S T : Finset ℝ) (t : ℝ) (ht : t ∈ T) :
    t ∈ groupFiber S T (groupOf S T t ht) := Finset.mem_filter.mpr ⟨ht, rfl⟩

theorem groupFiber_bounds (S T : Finset ℝ) (g : SpectralGroup S T) (t : ℝ)
    (ht : t ∈ groupFiber S T g) : groupLo S T g ≤ t ∧ t ≤ groupHi S T g := by
  exact ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩

/-- Every σ-point lies at least one beyond the group hull on one side. -/
theorem sigma_outside_group (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g : SpectralGroup S T) (s : ℝ) (hs : s ∈ S) :
    s ≤ groupLo S T g - 1 ∨ groupHi S T g + 1 ≤ s := by
  by_cases hm : s ∈ g.val
  · have hl : s < groupLo S T g := by
      rw [← groupLo_signature S T g] at hm
      exact (Finset.mem_filter.mp hm).2
    have h := hsep s hs _ (Finset.mem_filter.mp (groupLo_mem S T g)).1
    rw [abs_of_neg (sub_neg.mpr hl)] at h
    exact Or.inl (by linarith)
  · have hh : groupHi S T g ≤ s := by
      by_contra h
      apply hm
      rw [← groupHi_signature S T g]
      exact Finset.mem_filter.mpr ⟨hs, lt_of_not_ge h⟩
    have h := hsep s hs _ (Finset.mem_filter.mp (groupHi_mem S T g)).1
    rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
    exact Or.inr (by linarith)

/-- Every foreign τ-point lies at least two beyond the group hull. -/
theorem tau_outside_group (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g : SpectralGroup S T) (t : ℝ) (ht : t ∈ T)
    (hforeign : gapSignature S t ≠ g.val) :
    t ≤ groupLo S T g - 2 ∨ groupHi S T g + 2 ≤ t := by
  by_contra h
  push Not at h
  apply hforeign
  rw [← groupLo_signature S T g]
  apply Finset.ext
  intro s
  by_cases hs : s ∈ S
  · simp only [gapSignature, Finset.mem_filter, hs, true_and]
    rcases sigma_outside_group S T hsep g s hs with hleft | hright
    · have hl : s < groupLo S T g := by linarith
      have hst : s < t := by
        by_contra hst
        have hp := hsep s hs t ht
        rw [abs_of_nonneg (by linarith)] at hp
        linarith
      exact ⟨fun _ => hl, fun _ => hst⟩
    · have hl : ¬s < groupLo S T g := by linarith [groupLo_le_hi S T g]
      have hst : ¬s < t := by
        intro hst
        have hp := hsep s hs t ht
        rw [abs_of_neg (sub_neg.mpr hst)] at hp
        linarith
      simp [hl, hst]
  · simp [gapSignature, hs]

/-- The hulls of two different groups have distance at least two. -/
theorem group_hulls_separated (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g k : SpectralGroup S T) (hne : g ≠ k) :
    groupHi S T g + 2 ≤ groupLo S T k ∨ groupHi S T k + 2 ≤ groupLo S T g := by
  have hforeign (i j : SpectralGroup S T) (hij : i ≠ j) :
      gapSignature S (groupLo S T j) ≠ i.val := by
    rw [groupLo_signature]
    intro h
    exact hij (Subtype.ext h.symm)
  by_cases hlo : groupLo S T g ≤ groupLo S T k
  · have ht := (Finset.mem_filter.mp (groupLo_mem S T k)).1
    rcases tau_outside_group S T hsep g _ ht (hforeign g k hne) with h | h
    · linarith
    · exact Or.inl h
  · have ht := (Finset.mem_filter.mp (groupLo_mem S T g)).1
    rcases tau_outside_group S T hsep k _ ht (hforeign k g (Ne.symm hne)) with h | h
    · linarith
    · exact Or.inr h

noncomputable def groupCenter (S T : Finset ℝ) (g : SpectralGroup S T) : ℝ :=
  (groupLo S T g + groupHi S T g) / 2
noncomputable def groupHalfWidth (S T : Finset ℝ) (g : SpectralGroup S T) : ℝ :=
  (groupHi S T g - groupLo S T g) / 2

theorem groupHalfWidth_nonneg (S T : Finset ℝ) (g : SpectralGroup S T) :
    0 ≤ groupHalfWidth S T g := by unfold groupHalfWidth; linarith [groupLo_le_hi S T g]

noncomputable def groupParameters (S T : Finset ℝ) (g : SpectralGroup S T) : GroupParameters :=
  GroupParameters.ofHalfWidth (groupHalfWidth S T g) (groupHalfWidth_nonneg S T g)

theorem sigma_group_distance (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g : SpectralGroup S T) (s : ℝ) (hs : s ∈ S) :
    groupHalfWidth S T g + 1 ≤ |s - groupCenter S T g| := by
  rcases sigma_outside_group S T hsep g s hs with h | h
  · have hp := neg_le_abs (s - groupCenter S T g)
    dsimp [groupCenter, groupHalfWidth] at hp ⊢
    linarith
  · have hp := le_abs_self (s - groupCenter S T g)
    dsimp [groupCenter, groupHalfWidth] at hp ⊢
    linarith

theorem own_group_distance (S T : Finset ℝ) (g : SpectralGroup S T) (t : ℝ)
    (ht : t ∈ groupFiber S T g) : |t - groupCenter S T g| ≤ groupHalfWidth S T g := by
  have hb := groupFiber_bounds S T g t ht
  rw [abs_le]
  dsimp [groupCenter, groupHalfWidth]
  constructor <;> linarith

theorem foreign_group_distance (S T : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|) (g : SpectralGroup S T) (t : ℝ) (ht : t ∈ T)
    (hforeign : gapSignature S t ≠ g.val) :
    groupHalfWidth S T g + 2 ≤ |t - groupCenter S T g| := by
  rcases tau_outside_group S T hsep g t ht hforeign with h | h
  · have hp := neg_le_abs (t - groupCenter S T g)
    dsimp [groupCenter, groupHalfWidth] at hp ⊢
    linarith
  · have hp := le_abs_self (t - groupCenter S T g)
    dsimp [groupCenter, groupHalfWidth] at hp ⊢
    linarith

end Proof
