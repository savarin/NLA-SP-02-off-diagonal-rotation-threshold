module

public import Proof.OperatorEigenCalculus
public import Proof.FiniteCoverLocalization
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite old labels, their projections, and the unchanged complementary spectral pieces. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def finiteOldLabel (f : SimpleFunc ℝ ℝ) (S : Set ℝ) : Finset ℝ := f.range.filter fun a => a ∈ S

@[simp] theorem mem_finiteOldLabel (f : SimpleFunc ℝ ℝ) (S : Set ℝ) (a : ℝ) :
    a ∈ finiteOldLabel f S ↔ a ∈ f.range ∧ a ∈ S := Finset.mem_filter

theorem preimage_finiteOldLabel (f : SimpleFunc ℝ ℝ) (S : Set ℝ) :
    f ⁻¹' (finiteOldLabel f S : Set ℝ) = f ⁻¹' S := by ext t; simp

theorem finiteOldLabel_cover (f : SimpleFunc ℝ ℝ) (S T : Set ℝ)
    (hcover : ∀ t, f t ∈ S ∪ T) (a : ℝ) (ha : a ∈ f.range) :
    a ∈ finiteOldLabel f S ∨ a ∈ finiteOldLabel f T := by
  have ha' : a ∈ Set.range f := by simpa using ha
  obtain ⟨t, rfl⟩ := ha'
  rcases hcover t with h | h <;> simp [ha, h]

theorem finiteOldLabel_projection (P : PVM E) (f : SimpleFunc ℝ ℝ) (S : Set ℝ)
    (hpre : f ⁻¹' S = S) (Pa : PVM E)
    (hPa : Pa.Represents (fullOperator (realSimpleIntegral P f))) :
    Pa.proj (finiteOldLabel f S : Set ℝ) = P.proj S := by
  rw [realSimpleIntegral_proj_eq P f Pa hPa _ (finiteOldLabel f S).finite_toSet.measurableSet,
    preimage_finiteOldLabel, hpre]

theorem old_point_mem_halfWindow (S T : Set ℝ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|) (a : ℝ) (ha : a ∈ S ∪ T) :
    a ∈ Proof.openNeighborhood S (d / 2) ↔ a ∈ S := by
  constructor
  · rintro ⟨s, hs, has⟩
    rcases ha with ha | ha
    · exact ha
    · have hh := hsep s hs a ha
      rw [abs_sub_comm] at hh
      linarith
  · intro h
    exact ⟨a, h, by simpa using half_pos hd⟩

theorem compression_complement_projection_zero (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (F : Finset E) (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (S T : Set ℝ) (hcover : ∀ t, f t ∈ S ∪ T)
    (d : ℝ) (hd : 0 < d) (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|)
    (Pa Pb : PVM E) (hPa : Pa.Represents (fullOperator (realSimpleIntegral P f)))
    (hPb : Pb.Represents (fullOperator (finitePerturbation P f F V))) :
    (Pa.proj (finiteOldLabel f S : Set ℝ) -
      Pb.proj (Proof.openNeighborhood (finiteOldLabel f S : Set ℝ) (d / 2))) *
      (1 - reducingProjection P f F) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have hsum : (∑ a ∈ f.range, P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) =
      (1 - reducingProjection P f F) x := by
    simpa only [sum_apply, one_apply_eq_self] using
      congrArg (fun L : E →L[ℂ] E => L ((1 - reducingProjection P f F) x)) (sum_pieces_eq_one P f)
  change (Pa.proj (finiteOldLabel f S : Set ℝ) -
    Pb.proj (Proof.openNeighborhood (finiteOldLabel f S : Set ℝ) (d / 2)))
    ((1 - reducingProjection P f F) x) = 0
  rw [← hsum, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  let y := P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)
  have heA : fullOperator (realSimpleIntegral P f) ⟨y, Submodule.mem_top⟩ = (a : ℂ) • y :=
    congrArg (fun L : E →L[ℂ] E => L ((1 - reducingProjection P f F) x))
      (realSimpleIntegral_mul_piece P f a ha)
  have heB : fullOperator (finitePerturbation P f F V) ⟨y, Submodule.mem_top⟩ = (a : ℂ) • y :=
    complement_piece_eigenvalue P f F V a ha x
  have hp := PVM.Represents.proj_apply_of_eigenvalue Pa (fullOperator (realSimpleIntegral P f))
    (fullOperator_isSelfAdjoint _ (realSimpleIntegral_isSelfAdjoint P f)) hPa
    ⟨y, Submodule.mem_top⟩ a heA (finiteOldLabel f S : Set ℝ)
    (finiteOldLabel f S).finite_toSet.measurableSet
  have hq := PVM.Represents.proj_apply_of_eigenvalue Pb (fullOperator (finitePerturbation P f F V))
    (fullOperator_isSelfAdjoint _ (finitePerturbation_isSelfAdjoint P f F V hV)) hPb
    ⟨y, Submodule.mem_top⟩ a heB (Proof.openNeighborhood (finiteOldLabel f S : Set ℝ) (d / 2))
    (measurableSet_openNeighborhood _ _)
  have hmem := old_point_mem_halfWindow (finiteOldLabel f S : Set ℝ) (finiteOldLabel f T : Set ℝ)
    d hd (fun s hs t ht => hsep s (mem_finiteOldLabel f S s |>.mp hs |>.2)
      t (mem_finiteOldLabel f T t |>.mp ht |>.2)) a (finiteOldLabel_cover f S T hcover a ha)
  change Pa.proj _ y - Pb.proj _ y = 0
  rw [hp, hq]
  simp only [hmem]
  by_cases hm : a ∈ (finiteOldLabel f S : Set ℝ)
  · simp only [ite_eq_left hm, one_smul, sub_self]
  · simp only [ite_eq_right hm, zero_smul, sub_self]

end Proof.Operator
