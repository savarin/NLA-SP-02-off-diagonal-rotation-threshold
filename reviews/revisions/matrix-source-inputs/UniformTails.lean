module

public import Proof.FourierSeparation
public import Proof.SpectralFamily
import Mathlib.Tactic

set_option linter.style.header false

/-! Section 6: uniform spectral tails, with the singular-vector equation stated explicitly. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- Points at distance at least t from S. -/
def farFrom (S : Set ℝ) (t : ℝ) : Set ℝ :=
  {x | ∀ s ∈ S, t ≤ |x - s|}

theorem farFrom_openNeighborhood_separated (S : Set ℝ) (t δ : ℝ) :
    ∀ x ∈ farFrom S t, ∀ y ∈ openNeighborhood S δ, t - δ ≤ |x - y| := by
  rintro x hx y ⟨s, hs, hy⟩
  have htriangle : |x - s| ≤ |x - y| + |y - s| := by
    simpa using abs_sub_le x y s
  have hfar := hx s hs
  linarith

theorem farFrom_near_compl_separated (S : Set ℝ) (t : ℝ) :
    ∀ x ∈ farFrom S t, ∀ y ∈ (farFrom S (t / 2))ᶜ, t / 2 ≤ |x - y| := by
  intro x hx y hy
  change ¬ ∀ s ∈ S, t / 2 ≤ |y - s| at hy
  push_neg at hy
  obtain ⟨s, hs, hys⟩ := hy
  have htriangle : |x - s| ≤ |x - y| + |y - s| := by
    simpa using abs_sub_le x y s
  have hfar := hx s hs
  linarith

theorem spectralProjections_commute (B : Matrix (Fin n) (Fin n) ℂ) (hB : B.IsHermitian)
    (S T : Set ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    toEuclideanLin (spectralProjection B hB S) (toEuclideanLin (spectralProjection B hB T) z) =
      toEuclideanLin (spectralProjection B hB T) (toEuclideanLin (spectralProjection B hB S) z) := by
  apply ext_basis hB.eigenvectorBasis
  intro j
  simp only [inner_spectralProjection]
  ring

/-- The new-spectral far tail used before (ztail). -/
theorem uniform_new_tail (C : ℝ) (hC : 1 ≤ C)
    (hsep : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
      (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
      ‖spectralProjection A hA I * spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (S F : Set ℝ) (q t : ℝ) (hq : 3 / 4 ≤ q ^ 2) (ht : 1 ≤ t)
    (hV : ‖B - A‖ ≤ 1) (z : EuclideanSpace ℂ (Fin n)) (hz : ‖z‖ = 1)
    (hsing : toEuclideanLin (spectralProjection B hB F)
      (toEuclideanLin (spectralProjection A hA S) z) = ((q ^ 2 : ℝ) : ℂ) • z) :
    ‖toEuclideanLin (spectralProjection B hB (farFrom S (t / 2))) z‖ ≤ 4 * C / t := by
  let R := spectralProjection B hB (farFrom S (t / 2))
  let P := spectralProjection A hA S
  let Fm := spectralProjection B hB F
  have hgap : 0 < t / 2 := by linarith
  have hsep' := hsep B A hB hA (farFrom S (t / 2)) S (t / 2) hgap (by
    intro s hs u hu
    exact hs u hu)
  have he : ((q ^ 2 : ℝ) : ℂ) • toEuclideanLin R z =
      toEuclideanLin Fm (toEuclideanLin (R * P) z) := by
    rw [← map_smul, ← hsing]
    rw [spectralProjections_commute]
    simp only [Fm, R, P, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  have hb := spectralProjection_apply_norm_le B hB F (toEuclideanLin (R * P) z)
  rw [← he, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg q)] at hb
  have hop := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (R * P)).le_opNorm z
  change ‖toEuclideanLin (R * P) z‖ ≤ _ at hop
  rw [l2_opNorm_toEuclideanCLM, hz, mul_one] at hop
  have hn : q ^ 2 * ‖toEuclideanLin R z‖ ≤ C / (t / 2) := by
    apply (hb.trans hop).trans (hsep'.trans _)
    rw [norm_sub_rev]
    apply div_le_div_of_nonneg_right _ hgap.le
    nlinarith
  have hh := (le_div_iff₀ hgap).mp hn
  apply (le_div_iff₀ (by linarith : 0 < t)).mpr
  nlinarith [norm_nonneg (toEuclideanLin R z)]

/-- Equation (ytail), using exactly the first singular-vector equation needed by the paper.
ProjectionSingular derives that equation from the norm-attainer; UniformAssembly connects it. -/
theorem uniform_y_tail (C : ℝ) (hC : 1 ≤ C)
    (hsep : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
      (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
      ‖spectralProjection A hA I * spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (S : Set ℝ) (δ q ρ t : ℝ) (hδ : δ < 1 / 2) (hq : 3 / 4 ≤ q ^ 2)
    (hq1 : q ≤ 1) (hρ : 0 ≤ ρ) (ht : 1 ≤ t) (hV : ‖B - A‖ ≤ 1)
    (y : EuclideanSpace ℂ (Fin n))
    (hsing : toEuclideanLin (spectralProjection A hA Sᶜ)
      (toEuclideanLin (spectralProjection B hB (openNeighborhood S δ)) y) = (q ^ 2 : ℝ) • y)
    (hQy : ‖toEuclideanLin (spectralProjection B hB (openNeighborhood S δ)) y‖ = q * ρ) :
    ‖toEuclideanLin (spectralProjection A hA (farFrom S t)) y‖ ≤ 4 * C * ρ / t := by
  let R := spectralProjection A hA (farFrom S t)
  let P' := spectralProjection A hA Sᶜ
  let Q := spectralProjection B hB (openNeighborhood S δ)
  have hqpos : 0 < q ^ 2 := by linarith
  have hgap : 0 < t - δ := by linarith
  have hRQ := hsep A B hA hB (farFrom S t) (openNeighborhood S δ) (t - δ) hgap
    (farFrom_openNeighborhood_separated S t δ)
  have hRcomp : R * P' = R := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro z
    apply ext_basis hA.eigenvectorBasis
    intro j
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    change inner ℂ (hA.eigenvectorBasis j)
      (toEuclideanLin R (toEuclideanLin P' z)) = _
    dsimp only [R, P']
    rw [inner_spectralProjection, inner_spectralProjection, inner_spectralProjection]
    by_cases hj : hA.eigenvalues j ∈ farFrom S t
    · have hnot : hA.eigenvalues j ∉ S := by
        intro hs
        have hh := hj _ hs
        simp only [sub_self, abs_zero] at hh
        linarith
      simp [hj, hnot]
    · simp [hj]
  have hsingC : toEuclideanLin P' (toEuclideanLin Q y) = (q ^ 2 : ℂ) • y := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hsing
    change toEuclideanLin P' (toEuclideanLin Q y) = ((q ^ 2 : ℝ) : ℂ) • y at hsing
    simpa only [Complex.ofReal_pow] using hsing
  have he : (q ^ 2 : ℂ) • toEuclideanLin R y = toEuclideanLin (R * Q) y := by
    rw [← map_smul, ← hsingC]
    change toEuclideanLin R (toEuclideanLin P' (toEuclideanLin Q y)) = _
    have hh := congrArg (fun M => toEuclideanLin M (toEuclideanLin Q y)) hRcomp
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hh
  have hn : q ^ 2 * ‖toEuclideanLin R y‖ ≤ C / (t - δ) * (q * ρ) := by
    have hop := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (R * Q)).le_opNorm y
    -- Apply RQ to Qy instead, using Q²=Q, to retain the small norm qρ.
    have hid : toEuclideanLin Q (toEuclideanLin Q y) = toEuclideanLin Q y :=
      spectralProjection_idem B hB _ y
    have hb := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (R * Q)).le_opNorm
      (toEuclideanLin Q y)
    change ‖toEuclideanLin (R * Q) (toEuclideanLin Q y)‖ ≤
      ‖toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (R * Q)‖ * ‖toEuclideanLin Q y‖ at hb
    have hsame : toEuclideanLin (R * Q) (toEuclideanLin Q y) = toEuclideanLin (R * Q) y := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      change toEuclideanLin R (toEuclideanLin Q (toEuclideanLin Q y)) = _
      rw [hid]
    rw [hsame, ← he, norm_smul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg q),
      l2_opNorm_toEuclideanCLM, hQy] at hb
    apply hb.trans
    apply mul_le_mul_of_nonneg_right _ (by rw [← hQy]; positivity)
    calc
      ‖R * Q‖ ≤ C * ‖B - A‖ / (t - δ) := hRQ
      _ ≤ C / (t - δ) := by
        apply div_le_div_of_nonneg_right _ hgap.le
        nlinarith
  have hqρ : q * ρ ≤ ρ := mul_le_of_le_one_left hρ hq1
  have hden : 0 ≤ C / (t - δ) := div_nonneg (by linarith) hgap.le
  have hn' : q ^ 2 * ‖toEuclideanLin R y‖ ≤ C * ρ / (t - δ) := by
    have hh := hn.trans (mul_le_mul_of_nonneg_left hqρ hden)
    simpa [div_mul_eq_mul_div] using hh
  have hproduct := (le_div_iff₀ hgap).mp hn'
  apply (le_div_iff₀ (by linarith : 0 < t)).mpr
  have hnorm := norm_nonneg (toEuclideanLin R y)
  have hfactor : t / 4 ≤ q ^ 2 * (t - δ) := by
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hfactor hnorm]

set_option maxHeartbeats 800000 in
-- Finite spectral sums and the matrix/continuous-linear-map coercions need extra elaboration steps.
/-- Equation (ztail) before restricting to the own-group rows. The new tail hypothesis is
supplied by `uniform_new_tail`; the orthogonality assumptions are exactly disjoint group bands. -/
theorem uniform_group_tail {I : Type*} [Fintype I] (C : ℝ) (hC : 1 ≤ C)
    (hsep : ∀ (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
      (hB : B.IsHermitian) (I J : Set ℝ) (l : ℝ), 0 < l →
      (∀ s ∈ I, ∀ t ∈ J, l ≤ |s - t|) →
      ‖spectralProjection A hA I * spectralProjection B hB J‖ ≤ C * ‖B - A‖ / l)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (S : Set ℝ) (t : ℝ) (ht : 1 ≤ t) (hV : ‖B - A‖ ≤ 1)
    (bands : I → Set ℝ) (hdisj : ∀ i j, i ≠ j → Disjoint (bands i) (bands j))
    (x : I → EuclideanSpace ℂ (Fin n))
    (hsupp : ∀ i, toEuclideanLin (spectralProjection B hB (bands i)) (x i) = x i)
    (hunit : (∑ i, ‖x i‖ ^ 2) = 1)
    (hnew : ‖toEuclideanLin (spectralProjection B hB (farFrom S (t / 2))) (∑ i, x i)‖ ≤
      4 * C / t) :
    familyNorm (fun i => toEuclideanLin (spectralProjection A hA (farFrom S t)) (x i)) ≤
      6 * C / t := by
  let R := spectralProjection A hA (farFrom S t)
  let G := spectralProjection B hB (farFrom S (t / 2))
  let H := spectralProjection B hB (farFrom S (t / 2))ᶜ
  let a := fun i => toEuclideanLin R (toEuclideanLin G (x i))
  let b := fun i => toEuclideanLin R (toEuclideanLin H (x i))
  have ht0 : 0 < t := by linarith
  have hgap : 0 < t / 2 := by linarith
  have hcomp (i : I) : toEuclideanLin H (x i) = x i - toEuclideanLin G (x i) := by
    change toEuclideanCLM (n := Fin n) (𝕜 := ℂ) H (x i) = _
    dsimp only [H]
    rw [spectralProjection_compl, map_sub, map_one]
    rfl
  have ha : familyNorm a ≤ 4 * C / t := by
    apply (familyNorm_pointwise_bound a (fun i => toEuclideanLin G (x i)) 1 zero_le_one
      (fun i => by simpa only [one_mul] using
        spectralProjection_apply_norm_le A hA (farFrom S t) (toEuclideanLin G (x i)))).trans
    rw [one_mul, spectral_family_cutoff_mass B hB bands hdisj x hsupp]
    exact hnew
  have hop : ‖R * H‖ ≤ 2 * C / t := by
    have hh := hsep A B hA hB (farFrom S t) (farFrom S (t / 2))ᶜ (t / 2) hgap
      (farFrom_near_compl_separated S t)
    apply hh.trans
    calc
      C * ‖B - A‖ / (t / 2) ≤ C / (t / 2) := by
        apply div_le_div_of_nonneg_right _ hgap.le
        nlinarith
      _ = 2 * C / t := by ring
  have hxnorm : familyNorm x = 1 := by
    have hh := familyNorm_sq x
    rw [hunit] at hh
    nlinarith [familyNorm_nonneg x]
  have hb : familyNorm b ≤ 2 * C / t := by
    have hh := familyNorm_pointwise_bound b x (2 * C / t) (by positivity) (fun i => by
      have hb := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (R * H)).le_opNorm (x i)
      change ‖toEuclideanLin (R * H) (x i)‖ ≤ _ at hb
      rw [l2_opNorm_toEuclideanCLM] at hb
      have hb' : ‖b i‖ ≤ ‖R * H‖ * ‖x i‖ := by
        simpa only [b, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hb
      exact hb'.trans (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))
    simpa only [hxnorm, mul_one] using hh
  have hsplit : (fun i => toEuclideanLin R (x i)) = (fun i => a i + b i) := by
    funext i
    dsimp only [a, b]
    rw [hcomp, map_sub]
    abel
  change familyNorm (fun i => toEuclideanLin R (x i)) ≤ _
  rw [hsplit]
  have hh := (familyNorm_add a b).trans (add_le_add ha hb)
  convert hh using 1 <;> ring

end Proof
