import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open scoped InnerProductSpace

/-- Compare two complementary pieces at a common direction. -/
theorem Spatial.complement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y e a : E) (he : ‖e‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (support : ⟪e,x+y⟫_ℝ = ‖x+y‖) :
    ‖x‖ - ⟪e,x⟫_ℝ ≤ ‖x‖ + ‖y‖ - ‖x+y‖ ∧
    ‖x‖ + ‖y‖ - ‖x+y‖ ≤ (‖x‖ - ⟪a,x⟫_ℝ) + (‖y‖ - ⟪a,y⟫_ℝ) := by
  have hy := (real_inner_le_norm e y).trans (mul_le_of_le_one_left (norm_nonneg _) he)
  have ha' := (real_inner_le_norm a (x+y)).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  rw [inner_add_right] at support ha'
  constructor <;> linarith
