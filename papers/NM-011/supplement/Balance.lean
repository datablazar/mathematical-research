import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

-- Only the exponent balance after the analytic reduction in Section 1.
theorem balance (q : ℝ) (hq : 0 ≤ q) :
    min (1-q) (q+q^2-1) ≤ 2-Real.sqrt 3 ∧
    2-Real.sqrt 3 ≤ max (1-q) (q+q^2-1) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  rcases le_total q (Real.sqrt 3 - 1) with h | h
  · have m := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 3 + q by linarith)
    exact ⟨min_le_of_right_le (by nlinarith), le_max_of_le_left (by linarith)⟩
  · have m := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 3 + q by linarith)
    exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by nlinarith)⟩

theorem attained :
    let q := Real.sqrt 3 - 1
    0 < q ∧ q < 1 ∧ 1-q = 2-Real.sqrt 3 ∧ q+q^2-1 = 2-Real.sqrt 3 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  dsimp
  constructor
  · nlinarith
  constructor
  · nlinarith
  exact ⟨by linarith, by nlinarith⟩

#print axioms balance
#print axioms attained
