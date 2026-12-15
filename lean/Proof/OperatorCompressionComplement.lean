module

public import Proof.OperatorFiniteBlock
import Mathlib.Tactic

set_option linter.style.header false

/-! The complement of a finite reducing compression consists of unchanged old spectral pieces. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem reducingProjection_idempotent (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E) :
    reducingProjection P f F * reducingProjection P f F = reducingProjection P f F :=
  (reducingSpace P f F).isIdempotentElem_starProjection

theorem compression_preserves_reducingSpace (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (F : Finset E) (V : E →L[ℂ] E) (x : E) :
    (reducingProjection P f F * V * reducingProjection P f F) x ∈ reducingSpace P f F :=
  (reducingSpace P f F).starProjection_apply_mem _

theorem finitePerturbation_preserves (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (x : E) (hx : x ∈ reducingSpace P f F) :
    finitePerturbation P f F V x ∈ reducingSpace P f F :=
  (reducingSpace P f F).add_mem
    (realSimpleIntegral_preserves_reducingSpace P f F x hx)
    (compression_preserves_reducingSpace P f F V x)

theorem complement_piece_projection_zero (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (a : ℝ) (x : E) :
    reducingProjection P f F (P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) = 0 := by
  let R := reducingProjection P f F
  let Ea := P.proj (f ⁻¹' {a})
  have hcomm : Ea * R = R * Ea := piece_commute_reducingProjection P f F a
  have hR : R * R = R := reducingProjection_idempotent P f F
  have he : R * (Ea * (1 - R)) = 0 := by
    calc
      _ = Ea * (R * (1 - R)) := by rw [← mul_assoc, ← hcomm, mul_assoc]
      _ = 0 := by rw [mul_sub, mul_one, hR, sub_self, mul_zero]
  exact congrArg (fun T : E →L[ℂ] E => T x) he

theorem complement_piece_eigenvalue (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (a : ℝ) (ha : a ∈ f.range) (x : E) :
    finitePerturbation P f F V (P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) =
      (a : ℂ) • P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x) := by
  have he := congrArg (fun T : E →L[ℂ] E => T ((1 - reducingProjection P f F) x))
    (realSimpleIntegral_mul_piece P f a ha)
  simpa only [finitePerturbation, add_apply, mul_apply_eq_comp,
    complement_piece_projection_zero, map_zero, add_zero, smul_apply] using he

/-- Equality on the finite reducing block and on every old complement piece gives equality globally. -/
theorem operator_eq_of_reducing_pieces (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (S T : E →L[ℂ] E)
    (hblock : ∀ x ∈ reducingSpace P f F, S x = T x)
    (hcomp : ∀ a ∈ f.range, ∀ x : E,
      S (P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) =
        T (P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x))) : S = T := by
  apply ContinuousLinearMap.ext
  intro x
  have hsum : (∑ a ∈ f.range, P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) =
      (1 - reducingProjection P f F) x := by
    simpa only [sum_apply, one_apply_eq_self] using
      congrArg (fun L : E →L[ℂ] E => L ((1 - reducingProjection P f F) x)) (sum_pieces_eq_one P f)
  have hx : x = reducingProjection P f F x +
      ∑ a ∈ f.range, P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x) := by
    rw [hsum, sub_apply, one_apply_eq_self]
    abel
  calc
    S x = S (reducingProjection P f F x) +
        ∑ a ∈ f.range, S (P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) := by
      conv_lhs => rw [hx]
      rw [map_add, map_sum]
    _ = T (reducingProjection P f F x) +
        ∑ a ∈ f.range, T (P.proj (f ⁻¹' {a}) ((1 - reducingProjection P f F) x)) := by
      have hRx : reducingProjection P f F x ∈ reducingSpace P f F :=
        (reducingSpace P f F).starProjection_apply_mem x
      rw [hblock (reducingProjection P f F x) hRx]
      congr 1
      exact Finset.sum_congr rfl fun a ha => hcomp a ha x
    _ = T x := by rw [← map_sum, ← map_add, ← hx]

end Proof.Operator
