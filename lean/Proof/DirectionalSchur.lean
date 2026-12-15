module

public import Proof.SchurReduction
import Mathlib.Tactic

set_option linter.style.header false

/-! The directional same-side distance-product exclusion test from Section 2. -/

@[expose] public section

namespace Proof

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The inverse block is bounded above and below using only distances on the corresponding side. -/
theorem schurInverse_quadratic_bounds (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) (t bp bm : ℝ) (hbp : 0 < bp) (hbm : 0 < bm)
    (hp : ∀ j, hA.eigenvalues j ∉ S → t < hA.eigenvalues j → bp ≤ hA.eigenvalues j - t)
    (hm : ∀ j, hA.eigenvalues j ∉ S → hA.eigenvalues j < t → bm ≤ t - hA.eigenvalues j)
    (z : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ z (toEuclideanLin (schurInverse A hA S t) z)).re ≤ (1 / bp) * ‖z‖ ^ 2 ∧
    -(1 / bm) * ‖z‖ ^ 2 ≤ (inner ℂ z (toEuclideanLin (schurInverse A hA S t) z)).re := by
  constructor
  · apply spectralMultiplier_quadratic_le
    intro j
    by_cases hj : hA.eigenvalues j ∈ S
    · simp only [hj, ite_true]
      exact (one_div_pos.mpr hbp).le
    · simp only [hj, ite_false]
      by_cases ht : t < hA.eigenvalues j
      · exact one_div_le_one_div_of_le hbp (hp j hj ht)
      · exact (one_div_nonpos.mpr (by linarith)).trans (one_div_pos.mpr hbp).le
  · apply le_spectralMultiplier_quadratic
    intro j
    by_cases hj : hA.eigenvalues j ∈ S
    · simp only [hj, ite_true]
      exact neg_nonpos.mpr (one_div_pos.mpr hbm).le
    · simp only [hj, ite_false]
      by_cases ht : hA.eigenvalues j < t
      · have h := one_div_le_one_div_of_le hbm (hm j hj ht)
        have heq : 1 / (hA.eigenvalues j - t) = -(1 / (t - hA.eigenvalues j)) := by
          rw [show hA.eigenvalues j - t = -(t - hA.eigenvalues j) by ring]
          simp only [one_div, inv_neg]
        rw [heq]
        linarith
      · exact (neg_nonpos.mpr (one_div_pos.mpr hbm).le).trans
          (one_div_nonneg.mpr (by linarith))

/-- The directional product test, with positive side-distance certificates. -/
theorem directional_schur_eigenvector_zero (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hV : V.IsHermitian) (S : Set ℝ) (t : ℝ)
    (hne : ∀ j, hA.eigenvalues j ≠ t)
    (h₀ : spectralProjection A hA S * V * spectralProjection A hA S = 0)
    (h₁ : (1 - spectralProjection A hA S) * V * (1 - spectralProjection A hA S) = 0)
    (ap am bp bm w : ℝ) (hap : 0 < ap) (ham : 0 < am) (hbp : 0 < bp) (hbm : 0 < bm)
    (hnorm : ‖V‖ ^ 2 ≤ w) (hprodP : w < ap * bp) (hprodM : w < am * bm)
    (hσp : ∀ j, hA.eigenvalues j ∈ S → t < hA.eigenvalues j → ap ≤ hA.eigenvalues j - t)
    (hσm : ∀ j, hA.eigenvalues j ∈ S → hA.eigenvalues j < t → am ≤ t - hA.eigenvalues j)
    (hcp : ∀ j, hA.eigenvalues j ∉ S → t < hA.eigenvalues j → bp ≤ hA.eigenvalues j - t)
    (hcm : ∀ j, hA.eigenvalues j ∉ S → hA.eigenvalues j < t → bm ≤ t - hA.eigenvalues j)
    (z : EuclideanSpace ℂ (Fin n)) (heig : toEuclideanLin (A + V) z = (t : ℂ) • z) : z = 0 := by
  let p := toEuclideanLin (spectralProjection A hA S)
  let d := toEuclideanLin (spectralMultiplier A hA (fun j => hA.eigenvalues j - t))
  let v := toEuclideanLin V
  let r := toEuclideanLin (schurInverse A hA S t)
  let xp := toEuclideanLin (spectralProjection A hA (S ∩ Set.Ioi t)) z
  let xm := toEuclideanLin (spectralProjection A hA (S ∩ Set.Iio t)) z
  have hp := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralProjection_isHermitian A hA S)
  have hv := Matrix.isSymmetric_toEuclideanLin_iff.mpr hV
  have hsum : xp + xm = p z := by
    apply ext_basis hA.eigenvectorBasis
    intro j
    simp only [xp, xm, p, inner_add_right, inner_spectralProjection, Set.mem_inter_iff,
      Set.mem_Ioi, Set.mem_Iio]
    by_cases hj : hA.eigenvalues j ∈ S
    · rcases lt_or_gt_of_ne (hne j) with ht | ht <;> simp [hj, ht, ht.not_gt]
    · simp [hj]
  have hsuppP (j : Fin n) (hj : inner ℂ (hA.eigenvectorBasis j) xp ≠ 0) :
      hA.eigenvalues j ∈ S ∩ Set.Ioi t := by
    by_contra h
    exact hj (spectralProjection_support A hA (S ∩ Set.Ioi t) xp
      (spectralProjection_idem A hA (S ∩ Set.Ioi t) z) j h)
  have hsuppM (j : Fin n) (hj : inner ℂ (hA.eigenvectorBasis j) xm ≠ 0) :
      hA.eigenvalues j ∈ S ∩ Set.Iio t := by
    by_contra h
    exact hj (spectralProjection_support A hA (S ∩ Set.Iio t) xm
      (spectralProjection_idem A hA (S ∩ Set.Iio t) z) j h)
  have hpx (x : EuclideanSpace ℂ (Fin n))
      (hsupp : ∀ j, inner ℂ (hA.eigenvectorBasis j) x ≠ 0 → hA.eigenvalues j ∈ S) : p x = x := by
    apply ext_basis hA.eigenvectorBasis
    intro j
    rw [inner_spectralProjection]
    by_cases hj : inner ℂ (hA.eigenvectorBasis j) x = 0
    · simp [hj]
    · simp [hsupp j hj]
  have hpxp : p xp = xp := hpx xp (fun j hj => (hsuppP j hj).1)
  have hpxm : p xm = xm := hpx xm (fun j hj => (hsuppM j hj).1)
  have hvnorm (x : EuclideanSpace ℂ (Fin n)) : ‖v x‖ ^ 2 ≤ w * ‖x‖ ^ 2 := by
    have h := (toEuclideanCLM (n := Fin n) (𝕜 := ℂ) V).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM] at h
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  have hdp : ap * ‖xp‖ ^ 2 ≤ (inner ℂ xp (d xp)).re :=
    le_spectralMultiplier_quadratic_support A hA _ ap xp
      (fun j hj => hσp j (hsuppP j hj).1 (hsuppP j hj).2)
  have hdm : (inner ℂ xm (d xm)).re ≤ -am * ‖xm‖ ^ 2 := by
    apply spectralMultiplier_quadratic_le_support
    intro j hj
    have h := hσm j (hsuppM j hj).1 (hsuppM j hj).2
    linarith
  have hpos := schur_positive_compression p d v r hp hv xp hpxp ap bp w hbp hdp
    (schurInverse_quadratic_bounds A hA S t bp bm hbp hbm hcp hcm (v xp)).1 (hvnorm xp)
  have hneg := schur_negative_compression p d v r hp hv xm hpxm am bm w hbm hdm
    (schurInverse_quadratic_bounds A hA S t bp bm hbp hbm hcp hcm (v xm)).2 (hvnorm xm)
  have hker : schurOperator p d v r (xp + xm) = 0 := by
    rw [hsum]
    exact spectralSchur_eigenvector_kernel A V hA S t hne h₀ h₁ z heig
  have ha : 0 < ap - w / bp := by
    rw [sub_pos, div_lt_iff₀ hbp]
    exact hprodP
  have hb : 0 < am - w / bm := by
    rw [sub_pos, div_lt_iff₀ hbm]
    exact hprodM
  have hx := signed_schur_kernel_zero (schurOperator p d v r)
    (spectralSchur_symmetric A V hA hV S t) xp xm hker _ _ ha hb hpos hneg
  have hpz : p z = 0 := by rw [← hsum, hx.1, hx.2, zero_add]
  have hred := schur_inverse_eigenvector A V hA S t hne h₁ z heig
  change r (v (p z)) = -(z - p z) at hred
  rw [hpz, map_zero, map_zero, sub_zero] at hred
  exact neg_eq_zero.mp hred.symm

end Proof
