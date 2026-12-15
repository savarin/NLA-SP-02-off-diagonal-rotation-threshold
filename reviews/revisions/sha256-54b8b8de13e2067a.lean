module

public import Proof.OperatorFiniteCompression
public import Proof.OperatorBounded
public import Spectral.PVM.Eigenvector
import Mathlib.Tactic

set_option linter.style.header false

/-! Spectral projections of a real simple spectral integral retain its original pieces. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open MeasureTheory ContinuousLinearMap
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem sum_pieces_eq_one (P : PVM E) (f : SimpleFunc ℝ ℝ) :
    (∑ a ∈ f.range, P.proj (f ⁻¹' {a})) = 1 := by
  rw [P.sum_proj_preimage]
  have he : f ⁻¹' (f.range : Set ℝ) = Set.univ := by ext t; simp
  rw [he, P.univ]

theorem proj_mul_piece_preimage (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) :
    P.proj (f ⁻¹' S) * P.proj (f ⁻¹' {a}) =
      if a ∈ S then P.proj (f ⁻¹' {a}) else 0 := by
  rw [← P.inter _ _ (f.measurable hS) (f.measurableSet_fiber a)]
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha]
    congr 1
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · exact And.right
    · intro h
      exact ⟨h.symm ▸ ha, h⟩
  · rw [ite_eq_right ha]
    have he : f ⁻¹' S ∩ f ⁻¹' {a} = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro ht h
      exact ha (h ▸ ht)
    rw [he, P.empty]

theorem realSimpleIntegral_proj_mul_piece (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (Q : PVM E) (hQ : Q.Represents (fullOperator (realSimpleIntegral P f)))
    (S : Set ℝ) (hS : MeasurableSet S) (a : ℝ) (ha : a ∈ f.range) :
    Q.proj S * P.proj (f ⁻¹' {a}) = if a ∈ S then P.proj (f ⁻¹' {a}) else 0 := by
  ext x
  have heigen : fullOperator (realSimpleIntegral P f)
      ⟨P.proj (f ⁻¹' {a}) x, Submodule.mem_top⟩ =
      (a : ℂ) • P.proj (f ⁻¹' {a}) x := by
    exact congrArg (fun T : E →L[ℂ] E => T x) (realSimpleIntegral_mul_piece P f a ha)
  have hh := PVM.Represents.proj_apply_of_eigenvalue Q (fullOperator (realSimpleIntegral P f))
    (fullOperator_isSelfAdjoint _ (realSimpleIntegral_isSelfAdjoint P f)) hQ
    ⟨P.proj (f ⁻¹' {a}) x, Submodule.mem_top⟩ a heigen S hS
  by_cases h : a ∈ S <;> simpa [h] using hh

/-- Every representing spectral measure of the simple integral is the original PVM's pushforward. -/
theorem realSimpleIntegral_proj_eq (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (Q : PVM E) (hQ : Q.Represents (fullOperator (realSimpleIntegral P f)))
    (S : Set ℝ) (hS : MeasurableSet S) : Q.proj S = P.proj (f ⁻¹' S) := by
  calc
    Q.proj S = Q.proj S * ∑ a ∈ f.range, P.proj (f ⁻¹' {a}) := by rw [sum_pieces_eq_one, mul_one]
    _ = ∑ a ∈ f.range, Q.proj S * P.proj (f ⁻¹' {a}) := Finset.mul_sum ..
    _ = ∑ a ∈ f.range, P.proj (f ⁻¹' S) * P.proj (f ⁻¹' {a}) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [realSimpleIntegral_proj_mul_piece P f Q hQ S hS a ha,
        proj_mul_piece_preimage P f S hS a]
    _ = P.proj (f ⁻¹' S) * ∑ a ∈ f.range, P.proj (f ⁻¹' {a}) := (Finset.mul_sum ..).symm
    _ = P.proj (f ⁻¹' S) := by rw [sum_pieces_eq_one, mul_one]

/-- A nonzero eigenvector of the simple integral has an eigenvalue in its finite labelled range. -/
theorem realSimpleIntegral_eigenvalue_mem_range (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (x : E) (hx : x ≠ 0) (c : ℝ) (heig : realSimpleIntegral P f x = (c : ℂ) • x) :
    c ∈ f.range := by
  let A := fullOperator (realSimpleIntegral P f)
  have hA : IsSelfAdjoint A := fullOperator_isSelfAdjoint _ (realSimpleIntegral_isSelfAdjoint P f)
  let Q := canonicalPVM A hA
  have hQ : Q.Represents A := canonicalPVM_represents A hA
  have hproj : Q.proj (Set.range f) = 1 := by
    rw [realSimpleIntegral_proj_eq P f Q hQ (Set.range f) f.finite_range.measurableSet]
    have he : f ⁻¹' Set.range f = Set.univ := by ext t; simp
    rw [he, P.univ]
  by_contra hc
  have hc' : c ∉ Set.range f := by simpa using hc
  have hh := PVM.Represents.proj_apply_of_eigenvalue Q A hA hQ
    ⟨x, Submodule.mem_top⟩ c heig (Set.range f) f.finite_range.measurableSet
  rw [hproj, one_apply_eq_self, ite_eq_right hc', zero_smul] at hh
  exact hx hh

end Proof.Operator
