module

public import Proof.OperatorApproximation
public import Spectral.PVM.Convergence
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

set_option linter.style.header false

/-! Finite reducing compressions indexed by finite sets of vectors, without separability. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open MeasureTheory Filter ContinuousLinearMap
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A self-adjoint operator preserving a closed subspace commutes with its projection. -/
theorem commute_starProjection_of_invariant (U : Submodule ℂ E) [U.HasOrthogonalProjection]
    (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
    (hinv : ∀ x ∈ U, T x ∈ U) : T * U.starProjection = U.starProjection * T := by
  ext x
  change T (U.starProjection x) = U.starProjection (T x)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hinv _ (U.starProjection_apply_mem x)
  · intro y hy
    rw [← map_sub]
    exact (hT.isSymmetric (x - U.starProjection x) y).trans
      (U.starProjection_inner_eq_zero x (T y) (hinv y hy))

def reducingGenerators (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E) : Finset E := by
  classical
  exact f.range.biUnion fun a => F.image fun x => P.proj (f ⁻¹' {a}) x

def reducingSpace (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E) : Submodule ℂ E :=
  Submodule.span ℂ (reducingGenerators P f F : Set E)

instance reducingSpace_finiteDimensional (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E) :
    FiniteDimensional ℂ (reducingSpace P f F) := by
  unfold reducingSpace
  infer_instance

theorem piece_mem_reducingSpace (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (a : ℝ) (ha : a ∈ f.range) (x : E) (hx : x ∈ F) :
    P.proj (f ⁻¹' {a}) x ∈ reducingSpace P f F := by
  classical
  apply Submodule.subset_span
  exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

theorem mem_reducingSpace (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (x : E) (hx : x ∈ F) : x ∈ reducingSpace P f F := by
  classical
  have hs : (∑ a ∈ f.range, P.proj (f ⁻¹' {a})) = 1 := by
    rw [P.sum_proj_preimage]
    have he : f ⁻¹' (f.range : Set ℝ) = Set.univ := by
      ext t
      simp
    rw [he, P.univ]
  have hxsum : (∑ a ∈ f.range, P.proj (f ⁻¹' {a}) x) = x := by
    simpa only [sum_apply, one_apply_eq_self] using congrArg (fun T : E →L[ℂ] E => T x) hs
  rw [← hxsum]
  exact Submodule.sum_mem _ fun a ha => piece_mem_reducingSpace P f F a ha x hx

theorem piece_mul_piece (P : PVM E) (f : SimpleFunc ℝ ℝ) (a b : ℝ) :
    P.proj (f ⁻¹' {a}) * P.proj (f ⁻¹' {b}) =
      if a = b then P.proj (f ⁻¹' {b}) else 0 := by
  classical
  rw [← P.inter _ _ (f.measurableSet_fiber a) (f.measurableSet_fiber b)]
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h]
    have he : f ⁻¹' {a} ∩ f ⁻¹' {b} = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro ha hb
      exact h (ha.symm.trans hb)
    rw [he, P.empty]

theorem piece_preserves_reducingSpace (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (a : ℝ) (x : E) (hx : x ∈ reducingSpace P f F) :
    P.proj (f ⁻¹' {a}) x ∈ reducingSpace P f F := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨b, hb, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      change (P.proj (f ⁻¹' {a}) * P.proj (f ⁻¹' {b})) y ∈ reducingSpace P f F
      rw [piece_mul_piece]
      split_ifs
      · exact piece_mem_reducingSpace P f F b hb y hy
      · simp
  | zero => simp
  | add x y hx hy ihx ihy => simpa using (reducingSpace P f F).add_mem ihx ihy
  | smul c x hx ih => simpa using (reducingSpace P f F).smul_mem c ih

def reducingProjection (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E) : E →L[ℂ] E :=
  (reducingSpace P f F).starProjection

theorem reducingProjection_apply (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (x : E) (hx : x ∈ F) : reducingProjection P f F x = x := by
  exact Submodule.starProjection_eq_self_iff.mpr (mem_reducingSpace P f F x hx)

theorem piece_commute_reducingProjection (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (a : ℝ) :
    P.proj (f ⁻¹' {a}) * reducingProjection P f F =
      reducingProjection P f F * P.proj (f ⁻¹' {a}) :=
  commute_starProjection_of_invariant (reducingSpace P f F) _
    (P.isOrthogonalProjection _ (f.measurableSet_fiber a)).1
    (piece_preserves_reducingSpace P f F a)

/-- Once the finite test set contains x and Vx, compression is exact on x. -/
theorem compression_apply_of_mem (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (x : E) (hx : x ∈ F) (hVx : V x ∈ F) :
    (reducingProjection P f F * V * reducingProjection P f F) x = V x := by
  simp only [mul_apply_eq_comp, reducingProjection_apply P f F x hx,
    reducingProjection_apply P f F (V x) hVx]

theorem realSimpleIntegral_commute_reducingProjection (P : PVM E)
    (f : SimpleFunc ℝ ℝ) (F : Finset E) :
    realSimpleIntegral P f * reducingProjection P f F =
      reducingProjection P f F * realSimpleIntegral P f := by
  classical
  simp only [realSimpleIntegral, P.simpleIntegral_map, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, piece_commute_reducingProjection]

theorem proj_eq_sum_fibres (P : PVM E) (f : SimpleFunc ℝ ℝ) (S : Set ℝ)
    (hpre : f ⁻¹' S = S) :
    P.proj S = ∑ a ∈ f.range.filter (fun a => a ∈ S), P.proj (f ⁻¹' {a}) := by
  classical
  rw [P.sum_proj_preimage]
  congr 1
  have he : f ⁻¹' (f.range.filter (fun a => a ∈ S) : Set ℝ) = f ⁻¹' S := by
    ext t
    simp
  rw [he, hpre]

theorem proj_commute_reducingProjection (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (S : Set ℝ) (hpre : f ⁻¹' S = S) :
    P.proj S * reducingProjection P f F = reducingProjection P f F * P.proj S := by
  classical
  rw [proj_eq_sum_fibres P f S hpre]
  simp only [Finset.sum_mul, Finset.mul_sum, piece_commute_reducingProjection]

theorem reducingProjection_isSelfAdjoint (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E) :
    IsSelfAdjoint (reducingProjection P f F) := isSelfAdjoint_starProjection _

theorem compression_norm_le (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) : ‖reducingProjection P f F * V * reducingProjection P f F‖ ≤ ‖V‖ := by
  have hR : ‖reducingProjection P f F‖ ≤ 1 := Submodule.starProjection_norm_le _
  calc
    _ ≤ ‖reducingProjection P f F‖ * ‖V‖ * ‖reducingProjection P f F‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖V‖ * 1 := by gcongr
    _ = ‖V‖ := by ring

/-- The finite-set net eventually agrees with V on each fixed vector. -/
theorem tendsto_compression (P : PVM E) (f : ℕ → SimpleFunc ℝ ℝ)
    (V : E →L[ℂ] E) (x : E) :
    Tendsto (fun i : ℕ × Finset E =>
      (reducingProjection P (f i.1) i.2 * V * reducingProjection P (f i.1) i.2) x)
      atTop (nhds (V x)) := by
  classical
  apply tendsto_const_nhds.congr'
  apply eventually_atTop.mpr
  refine ⟨(0, {x, V x}), fun i hi => ?_⟩
  exact (compression_apply_of_mem P (f i.1) i.2 V x
    (hi.2 (by simp)) (hi.2 (by simp))).symm

/-- Core convergence survives adding the finite reducing compressions of a bounded perturbation. -/
theorem tendsto_finitePerturbations (P : PVM E) (f : ℕ → SimpleFunc ℝ ℝ)
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E)
    (hcore : ∀ x : A.domain,
      Tendsto (fun n => realSimpleIntegral P (f n) (x : E)) atTop (nhds (A x)))
    (x : A.domain) :
    Tendsto (fun i : ℕ × Finset E =>
      (realSimpleIntegral P (f i.1) +
        reducingProjection P (f i.1) i.2 * V * reducingProjection P (f i.1) i.2) (x : E))
      atTop (nhds (boundedPerturbation A V x)) := by
  have hfst : Tendsto (Prod.fst : ℕ × Finset E → ℕ) atTop atTop := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  exact (hcore x |>.comp hfst).add (tendsto_compression P f V x)

theorem realSimpleIntegral_mul_piece (P : PVM E) (f : SimpleFunc ℝ ℝ) (b : ℝ)
    (hb : b ∈ f.range) :
    realSimpleIntegral P f * P.proj (f ⁻¹' {b}) = (b : ℂ) • P.proj (f ⁻¹' {b}) := by
  classical
  simp only [realSimpleIntegral, P.simpleIntegral_map, Finset.sum_mul, smul_mul_assoc,
    piece_mul_piece]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a ha hab
    simp [hab]
  · exact fun h => False.elim (h hb)

theorem realSimpleIntegral_preserves_reducingSpace (P : PVM E) (f : SimpleFunc ℝ ℝ)
    (F : Finset E) (x : E) (hx : x ∈ reducingSpace P f F) :
    realSimpleIntegral P f x ∈ reducingSpace P f F := by
  classical
  rw [realSimpleIntegral, P.simpleIntegral_map, sum_apply]
  apply Submodule.sum_mem
  intro a ha
  exact (reducingSpace P f F).smul_mem (a : ℂ)
    (piece_preserves_reducingSpace P f F a x hx)

/-- Compression preserves either zero diagonal block whenever the projections commute. -/
theorem compressed_diagonal_eq_zero {R : Type*} [Ring R] (P V Q : R)
    (hPQ : P * Q = Q * P) (hzero : P * V * P = 0) : P * (Q * V * Q) * P = 0 := by
  calc
    _ = (P * Q) * V * (Q * P) := by noncomm_ring
    _ = (Q * P) * V * (P * Q) := by rw [hPQ, ← hPQ]
    _ = Q * (P * V * P) * Q := by noncomm_ring
    _ = 0 := by rw [hzero, mul_zero, zero_mul]

def finitePerturbation (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) : E →L[ℂ] E :=
  realSimpleIntegral P f + reducingProjection P f F * V * reducingProjection P f F

theorem finitePerturbation_isSelfAdjoint (P : PVM E) (f : SimpleFunc ℝ ℝ) (F : Finset E)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) : IsSelfAdjoint (finitePerturbation P f F V) :=
  (realSimpleIntegral_isSelfAdjoint P f).add
    (hV.conjugate_self (reducingProjection_isSelfAdjoint P f F))

end Proof.Operator
