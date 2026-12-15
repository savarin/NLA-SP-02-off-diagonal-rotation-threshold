module

public import Proof.CanonicalQuantCancellation
public import Proof.QuantitativePenalty
public import Proof.GroupDefect
public import Proof.SingleGroupNorm
import Mathlib.Tactic

set_option linter.style.header false

/-! The actual matrix distributions Z,Y: equations (nonzero) and (penalty), following the paper. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

theorem complex_re_inner_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : E) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Parseval on the old complementary spectral indices, with repeated eigenvalues retained. -/
theorem old_complement_coeff_norm (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    (∑ j : OldIndex A hA Sᶜ, ‖inner ℂ (hA.eigenvectorBasis j) z‖ ^ 2) =
      ‖z - toEuclideanLin (spectralProjection A hA S) z‖ ^ 2 := by
  have h := congrArg (fun G : Matrix Unit Unit ℝ => G () ())
    (sum_spectralRowGram A hA Sᶜ (fun _ : Unit => z))
  simp only [Matrix.sum_apply, spectralRowGram, realGram] at h
  simp_rw [complex_re_inner_self] at h
  have hQ : toEuclideanLin (spectralProjection A hA Sᶜ) z =
      z - toEuclideanLin (spectralProjection A hA S) z := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (spectralProjection A hA Sᶜ) z = _
    rw [spectralProjection_compl, map_sub, map_one]
    rfl
  simpa only [hQ] using h

abbrev ComplementIndex (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (S : Finset ℝ) :=
  OldIndex A hA (S : Set ℝ)ᶜ

noncomputable def canonicalOwn (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S T : Finset ℝ) (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (j : ComplementIndex A hA S) : SpectralGroup S T :=
  groupOf S T (hA.eigenvalues j) ((hspec j).resolve_left j.property)

noncomputable def canonicalRow (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S T : Finset ℝ) (x : SpectralGroup S T → EuclideanSpace ℂ (Fin n))
    (g : SpectralGroup S T) (j : ComplementIndex A hA S) : ℂ :=
  inner ℂ (hA.eigenvectorBasis j) (x g)

noncomputable def canonicalCost (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S T : Finset ℝ) (g : SpectralGroup S T) (j : ComplementIndex A hA S) : ℝ :=
  windowWeight (groupLeft S T g) (groupRight S T g) (hA.eigenvalues j) +
    (groupParameters S T g).exteriorGain (groupCenter S T g - hA.eigenvalues j)

noncomputable def canonicalMass (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S T : Finset ℝ) (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (j : ComplementIndex A hA S) : ℝ :=
  windowMass (groupLeft S T (canonicalOwn A hA S T hspec j))
    (groupRight S T (canonicalOwn A hA S T hspec j)) (hA.eigenvalues j)

/-- Actual canonical group vectors satisfy the two quantitative Section 5 estimates. -/
theorem canonical_distribution_estimates (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S T : Finset ℝ) (hS : S.Nonempty)
    (hspec : ∀ j, hA.eigenvalues j ∈ S ∨ hA.eigenvalues j ∈ T)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, 1 ≤ |s - t|)
    (h₀ : spectralProjection A hA (S : Set ℝ) * V * spectralProjection A hA (S : Set ℝ) = 0)
    (h₁ : (1 - spectralProjection A hA (S : Set ℝ)) * V *
      (1 - spectralProjection A hA (S : Set ℝ)) = 0)
    (hnorm : ‖V‖ ^ 2 ≤ 3 / 4) (x : SpectralGroup S T → EuclideanSpace ℂ (Fin n))
    (hband : ∀ g, toEuclideanLin (spectralProjection (A + V) (hA.add hV) (groupBand S T g)) (x g) = x g)
    (hunit : (∑ g, ‖x g‖ ^ 2) = 1) :
    let own := canonicalOwn A hA S T hspec
    let ξ := canonicalRow A hA S T x
    let τ := canonicalMass A hA S T hspec
    let Z := ∑ j, τ j * ‖ξ (own j) j‖ ^ 2
    let Y := ∑ j, τ j * ‖∑ g, ξ g j‖ ^ 2
    1 / 12 ≤ Z ∧ ∀ M : ℝ, 1 ≤ M →
      telEta M * (∑ j ∈ Finset.univ.filter (fun j : ComplementIndex A hA S => oldDistance S (hA.eigenvalues j) ≤ M),
        ‖(∑ g, ξ g j) - ξ (own j) j‖ ^ 2) ≤ 2 * Real.sqrt (Z * Y) := by
  classical
  let own := canonicalOwn A hA S T hspec
  let ξ := canonicalRow A hA S T x
  let τ := canonicalMass A hA S T hspec
  let γ := canonicalCost A hA S T
  change (1 / 12 : ℝ) ≤ (∑ j, τ j * ‖ξ (own j) j‖ ^ 2) ∧ ∀ M : ℝ, 1 ≤ M → _
  have hownmem (j : ComplementIndex A hA S) : hA.eigenvalues j ∈ groupFiber S T (own j) :=
    groupOf_mem S T _ ((hspec j).resolve_left j.property)
  have hτ (j : ComplementIndex A hA S) : 1 / 2 ≤ τ j :=
    (canonical_windowMass_bounds S T hS hsep (own j) _ (hownmem j)).1
  have howncost (j : ComplementIndex A hA S) : γ (own j) j = -τ j := by
    have hdist := own_group_distance S T (own j) (hA.eigenvalues j) (hownmem j)
    have he : (groupParameters S T (own j)).exteriorGain
        (groupCenter S T (own j) - hA.eigenvalues j) = 0 := by
      unfold GroupParameters.exteriorGain
      have hnot : ¬ (groupParameters S T (own j)).h + 2 ≤
          |groupCenter S T (own j) - hA.eigenvalues j| := by
        rw [abs_sub_comm, groupParameters_h]
        linarith
      simp only [hnot, false_and, ite_false]
    dsimp [γ, canonicalCost]
    rw [he, add_zero]
    dsimp [τ, canonicalMass, own, windowWeight, windowMass]
    ring
  have hforeign (j : ComplementIndex A hA S) (i : {i : SpectralGroup S T // i ≠ own j}) :
      1 ≤ γ i j := by
    have hne : gapSignature S (hA.eigenvalues j) ≠ i.val.val := by
      intro h
      apply i.property
      exact Subtype.ext h.symm
    have hw := canonical_foreign_weight_ge_one S T hsep i (hA.eigenvalues j)
      ((hspec j).resolve_left j.property) hne
    have he := (groupParameters S T i).exteriorGain_nonneg (groupCenter S T i - hA.eigenvalues j)
    dsimp [γ, canonicalCost]
    linarith
  have hσ (g : SpectralGroup S T) (s : ℝ) (hs : s ∈ S) :
      (groupParameters S T g).H ≤ |s - groupCenter S T g| := sigma_group_distance S T hsep g s hs
  have hcomp (g : SpectralGroup S T) (j : ComplementIndex A hA S) :
      |groupCenter S T g - hA.eigenvalues j| ≤ (groupParameters S T g).h ∨
        (groupParameters S T g).h + 2 ≤ |groupCenter S T g - hA.eigenvalues j| :=
    group_complement_distance S T hsep g _ ((hspec j).resolve_left j.property)
  have henergy (g : SpectralGroup S T) : (∑ j, γ g j * ‖ξ g j‖ ^ 2) ≤ 0 := by
    have h := single_group_band_weight_gain A V hA hV (S : Set ℝ) h₀ h₁ hnorm
      (groupParameters S T g) (groupCenter S T g)
      (fun j => by rw [abs_sub_comm]; exact hσ g _ j.property) (hcomp g) (x g) (hband g)
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    dsimp [γ, canonicalCost, ξ, canonicalRow]
    rw [← groupLeft_centered, ← groupRight_centered, windowWeight_centered _ _ _ (groupParameters S T g).H_pos]
  have hcost := group_foreign_cost_bound own γ τ ξ howncost henergy
  have hmass : (1 / 4 : ℝ) ≤ ∑ g, ∑ j, ‖ξ g j‖ ^ 2 := by
    have hp (g : SpectralGroup S T) : (1 / 4 : ℝ) * ‖x g‖ ^ 2 ≤ ∑ j, ‖ξ g j‖ ^ 2 := by
      change (1 / 4 : ℝ) * ‖x g‖ ^ 2 ≤
        ∑ j : OldIndex A hA (S : Set ℝ)ᶜ, ‖inner ℂ (hA.eigenvectorBasis j) (x g)‖ ^ 2
      rw [old_complement_coeff_norm]
      have h := single_group_complement_norm A V hA hV (S : Set ℝ) (groupParameters S T g)
        (groupCenter S T g) (hσ g) h₀ hnorm (x g) (hband g)
      nlinarith [norm_nonneg (x g), norm_nonneg (x g - toEuclideanLin (spectralProjection A hA (S : Set ℝ)) (x g))]
    have h := Finset.sum_le_sum (fun g (_ : g ∈ Finset.univ) => hp g)
    rwa [← Finset.mul_sum, hunit, mul_one] at h
  refine ⟨group_nonzero_mass own γ τ ξ hτ hforeign hcost hmass, ?_⟩
  intro M hM
  apply quantitative_group_penalty own γ τ (fun j => oldDistance S (hA.eigenvalues j)) ξ
    (fun j => by linarith [hτ j]) M (telEta M) hcost
  intro j
  exact canonical_quantitative_cancellation S T hS hsep (own j) (hA.eigenvalues j) (hownmem j)
    M hM (fun i => ξ i j)

end Proof
