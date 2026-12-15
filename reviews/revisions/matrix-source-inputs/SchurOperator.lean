module

public import Proof.SchurKernel
import Mathlib.Tactic

set_option linter.style.header false

/-! The self-adjoint compressed Schur operator and its quadratic form. -/

@[expose] public section

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def schurOperator (p d v r : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  p.comp (d.comp p) - p.comp (v.comp (r.comp (v.comp p)))

theorem schurOperator_symmetric (p d v r : E →ₗ[ℂ] E)
    (hp : p.IsSymmetric) (hd : d.IsSymmetric) (hv : v.IsSymmetric) (hr : r.IsSymmetric) :
    (schurOperator p d v r).IsSymmetric := by
  intro x y
  change inner ℂ (p (d (p x)) - p (v (r (v (p x))))) y =
    inner ℂ x (p (d (p y)) - p (v (r (v (p y)))))
  rw [inner_sub_left, inner_sub_right]
  congr 1
  · rw [hp, hd, hp]
  · rw [hp, hv, hr, hv, hp]

theorem schurOperator_quadratic (p d v r : E →ₗ[ℂ] E)
    (hp : p.IsSymmetric) (hv : v.IsSymmetric) (x : E) (hpx : p x = x) :
    (inner ℂ x (schurOperator p d v r x)).re =
      (inner ℂ x (d x)).re - (inner ℂ (v x) (r (v x))).re := by
  change (inner ℂ x (p (d (p x)) - p (v (r (v (p x)))))).re = _
  rw [hpx, inner_sub_right, Complex.sub_re,
    ← hp x (d x), ← hp x (v (r (v x))), hpx, ← hv x (r (v x))]

/-- A norm bound controls the inverse-block quadratic error on either side. -/
theorem schur_positive_compression (p d v r : E →ₗ[ℂ] E)
    (hp : p.IsSymmetric) (hv : v.IsSymmetric) (x : E) (hpx : p x = x)
    (a b w : ℝ) (hb : 0 < b)
    (hd : a * ‖x‖ ^ 2 ≤ (inner ℂ x (d x)).re)
    (hr : (inner ℂ (v x) (r (v x))).re ≤ (1 / b) * ‖v x‖ ^ 2)
    (hnorm : ‖v x‖ ^ 2 ≤ w * ‖x‖ ^ 2) :
    (a - w / b) * ‖x‖ ^ 2 ≤ (inner ℂ x (schurOperator p d v r x)).re := by
  rw [schurOperator_quadratic p d v r hp hv x hpx]
  have h := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hb).le
  have heq : (1 / b) * (w * ‖x‖ ^ 2) = (w / b) * ‖x‖ ^ 2 := by ring
  rw [heq] at h
  nlinarith

theorem schur_negative_compression (p d v r : E →ₗ[ℂ] E)
    (hp : p.IsSymmetric) (hv : v.IsSymmetric) (x : E) (hpx : p x = x)
    (a b w : ℝ) (hb : 0 < b)
    (hd : (inner ℂ x (d x)).re ≤ -a * ‖x‖ ^ 2)
    (hr : -(1 / b) * ‖v x‖ ^ 2 ≤ (inner ℂ (v x) (r (v x))).re)
    (hnorm : ‖v x‖ ^ 2 ≤ w * ‖x‖ ^ 2) :
    (inner ℂ x (schurOperator p d v r x)).re ≤ -(a - w / b) * ‖x‖ ^ 2 := by
  rw [schurOperator_quadratic p d v r hp hv x hpx]
  have h := mul_le_mul_of_nonneg_left hnorm (one_div_pos.mpr hb).le
  have heq : (1 / b) * (w * ‖x‖ ^ 2) = (w / b) * ‖x‖ ^ 2 := by ring
  rw [heq] at h
  nlinarith

end Proof
