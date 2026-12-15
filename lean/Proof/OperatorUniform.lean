module

public import Proof.OperatorCompressionSelector
import Mathlib.Tactic

set_option linter.style.header false

/-! A common finite-matrix constant passes to arbitrary self-adjoint operators and Hilbert spaces. -/

@[expose] public section

noncomputable section

namespace Proof.Operator

open ContinuousLinearMap MeasureTheory Filter
open scoped Classical Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The operator estimate with the same constant chosen before the Hilbert space. -/
theorem uniform_bound_from_compressions (C : ℝ) (hC : 1 ≤ C) (hsepC : MatrixSeparationBound C)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (S T : Set ℝ) (hS : MeasurableSet S) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hspec : operatorSpectrum A ⊆ S ∪ T) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|)
    (P : PVM E) (hP : P.Represents A)
    (hoff0 : P.proj S * V * P.proj S = 0)
    (hoff1 : (1 - P.proj S) * V * (1 - P.proj S) = 0)
    (hsmall : ‖V‖ < (Real.sqrt 3 / 2) * d) :
    ‖P.proj S - (canonicalPVM (boundedPerturbation A V)
      (boundedPerturbation_isSelfAdjoint A hA V hV)).proj (Proof.openNeighborhood S (d / 2))‖ ≤
      Proof.uniformTheta C := by
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨t₀, ht₀⟩ := hTne
  have hdisj : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro t hs ht
    have hh := hsep t hs t ht
    simp only [sub_self, abs_zero] at hh
    linarith
  let f := labelApprox S T hS s₀ t₀ hs₀ ht₀
  have hpre (n : ℕ) : (f n) ⁻¹' S = S := labelApprox_preimage_left S T hS s₀ t₀ hs₀ ht₀ hdisj n
  have hcover (n : ℕ) (t : ℝ) : f n t ∈ S ∪ T := by
    by_cases h : t ∈ S
    · exact Or.inl (labelApprox_mem_left S T hS s₀ t₀ hs₀ ht₀ n h)
    · exact Or.inr (labelApprox_mem_right S T hS s₀ t₀ hs₀ ht₀ n h)
  have hSn (n : ℕ) : (finiteOldLabel (f n) S).Nonempty := by
    refine ⟨f n s₀, (mem_finiteOldLabel _ _ _).mpr ⟨(f n).mem_range_self s₀, ?_⟩⟩
    exact labelApprox_mem_left S T hS s₀ t₀ hs₀ ht₀ n hs₀
  have hTn (n : ℕ) : (finiteOldLabel (f n) T).Nonempty := by
    refine ⟨f n t₀, (mem_finiteOldLabel _ _ _).mpr ⟨(f n).mem_range_self t₀, ?_⟩⟩
    exact labelApprox_mem_right S T hS s₀ t₀ hs₀ ht₀ n
      (fun h => Set.disjoint_left.mp hdisj h ht₀)
  let δ := Proof.physicalLocalizationRadius d ‖V‖
  have hδ0 : 0 ≤ δ := Proof.physicalLocalizationRadius_nonneg d ‖V‖ hd
  have hδ : δ < d / 2 := Proof.physicalLocalizationRadius_lt_half d ‖V‖ hd (norm_nonneg _) hsmall
  have hquad : ‖V‖ ^ 2 ≤ δ * (d + δ) := (Proof.physicalLocalizationRadius_equation d ‖V‖).ge
  let B := boundedPerturbation A V
  have hB : IsSelfAdjoint B := boundedPerturbation_isSelfAdjoint A hA V hV
  let Ti := fun i : ℕ × Finset E => fullOperator (finitePerturbation P (f i.1) i.2 V)
  have hTi : ∀ i, IsSelfAdjoint (Ti i) := fun i => fullOperator_isSelfAdjoint _
    (finitePerturbation_isSelfAdjoint P (f i.1) i.2 V hV)
  let Pi := fun i => canonicalPVM (Ti i) (hTi i)
  let Pai := fun n => canonicalPVM (fullOperator (realSimpleIntegral P (f n)))
    (fullOperator_isSelfAdjoint _ (realSimpleIntegral_isSelfAdjoint P (f n)))
  have hdom : ∀ i (x : B.domain), (x : E) ∈ (Ti i).domain := fun _ _ => Submodule.mem_top
  have hcoreA : ∀ x : A.domain,
      Tendsto (fun n => realSimpleIntegral P (f n) (x : E)) atTop (nhds (A x)) :=
    tendsto_labelApprox_on_domain A hA P hP S T hspec hS s₀ t₀ hs₀ ht₀
  have hcore : ∀ x : B.domain, Tendsto (fun i => Ti i ⟨x, hdom i x⟩) atTop (nhds (B x)) := by
    intro x
    exact tendsto_finitePerturbations P f A V hcoreA x
  have hEq (i : ℕ × Finset E) :
      (Pi i).integral (windowSelector S d δ) (windowSelector_continuous S d δ).measurable
        ⟨1, windowSelector_norm_le S d δ⟩ =
      (Pi i).proj (Proof.openNeighborhood (finiteOldLabel (f i.1) S : Set ℝ) (d / 2)) := by
    exact compression_selector_eq P (f i.1) i.2 V hV S T ⟨s₀, hs₀⟩ (hpre i.1) (hcover i.1)
      d δ hd hδ0 hδ hsep hquad hoff0 hoff1 (Pai i.1) (Pi i)
      (canonicalPVM_represents _ _) (canonicalPVM_represents _ _)
  have hid (i : ℕ × Finset E) :
      let F := (Pi i).integral (windowSelector S d δ) (windowSelector_continuous S d δ).measurable
        ⟨1, windowSelector_norm_le S d δ⟩
      F * F = F := by
    dsimp only
    rw [hEq]
    exact ((Pi i).isOrthogonalProjection _ (measurableSet_openNeighborhood _ _)).2
  have hbound (i : ℕ × Finset E) :
      ‖P.proj S - (Pi i).integral (windowSelector S d δ) (windowSelector_continuous S d δ).measurable
        ⟨1, windowSelector_norm_le S d δ⟩‖ ≤ Proof.uniformTheta C := by
    rw [hEq]
    exact compression_window_bound C hC hsepC P (f i.1) i.2 V hV S T (hpre i.1) (hcover i.1)
      (hSn i.1) (hTn i.1) d hd hsep hoff0 hoff1 hsmall (Pai i.1) (Pi i)
      (canonicalPVM_represents _ _) (canonicalPVM_represents _ _)
  exact projection_bound_of_core_selectors atTop B hB Ti hTi hdom hcore (windowSelector S d δ)
    (windowSelector_continuous S d δ) (windowSelector_norm_le S d δ)
    (Proof.openNeighborhood S (d / 2)) (measurableSet_openNeighborhood _ _)
    (windowSelector_idempotent S ⟨s₀, hs₀⟩ d δ hδ) hid (P.proj S)
    (Proof.uniformTheta C) (Proof.uniformTheta_bounds C hC).1 hbound

/-- The estimate holds for every representing pair, by intrinsic spectral-measure uniqueness. -/
theorem uniform_bound (C : ℝ) (hC : 1 ≤ C) (hsepC : MatrixSeparationBound C)
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (S T : Set ℝ) (hS : MeasurableSet S) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (hspec : operatorSpectrum A ⊆ S ∪ T) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|)
    (P Q : PVM E) (hP : P.Represents A) (hQ : Q.Represents (boundedPerturbation A V))
    (hoff0 : P.proj S * V * P.proj S = 0)
    (hoff1 : (1 - P.proj S) * V * (1 - P.proj S) = 0)
    (hsmall : ‖V‖ < (Real.sqrt 3 / 2) * d) :
    ‖P.proj S - Q.proj (Proof.openNeighborhood S (d / 2))‖ ≤ Proof.uniformTheta C := by
  have hB := boundedPerturbation_isSelfAdjoint A hA V hV
  have hEq := hQ.proj_eq_on_measurable hB (canonicalPVM_represents (boundedPerturbation A V) hB)
    (Proof.openNeighborhood S (d / 2)) (measurableSet_openNeighborhood _ _)
  rw [hEq]
  exact uniform_bound_from_compressions C hC hsepC A hA V hV S T hS hSne hTne
    hspec d hd hsep P hP hoff0 hoff1 hsmall

end Proof.Operator
