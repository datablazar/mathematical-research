import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open scoped InnerProductSpace

/-- Quantitative motion into a ball in a direction pointing strictly inward. -/
theorem Cone.inward {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z b : E) (u : ℝ) (hz : 0 < ‖z‖) (hb : ‖b‖ = 1)
    (hu : 0 ≤ u) (hub : u ≤ ⟪z,b⟫_ℝ) :
    u * ⟪z,b⟫_ℝ / (2*‖z‖) ≤ ‖z‖ - ‖z - u • b‖ := by
  have h := norm_sub_sq_real z (u • b)
  rw [real_inner_smul_right, norm_smul, hb, mul_one, Real.norm_eq_abs, abs_of_nonneg hu] at h
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hub hu, sq_nonneg (‖z‖ - ‖z - u • b‖)]
