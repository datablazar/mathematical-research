import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

-- a,b are the sum and difference coordinates divided by sqrt 2.
-- c is the remaining coordinate in the test plane, d the other one.
-- Q = 256 times the squared smoothed norm. Swapping the planes negates b.
theorem plane_bound (a b c d : ℝ) :
    (a+257*b)^2 + 2*(257*c)^2 ≤
      2*257*(a^2+257*(b^2+c^2+d^2)) := by
  nlinarith [sq_nonneg (a-257*b), sq_nonneg a, sq_nonneg d]

-- R = |x|, S = |Lx|. The lower bound 129/256 for S times
-- the plane Laplacian dominates the subtracted norm's contribution.
theorem plane_slack (R S : ℝ) (hr : 0 < R) (hs : 0 < S)
    (h : 256*S^2 ≤ 257*R^2) : (2/R)/8 < (129/256)/S := by
  have h2 : S < 2*R := by nlinarith
  rw [div_right_comm]
  apply (div_lt_div_iff₀ hr hs).mpr
  linarith

#print axioms plane_bound
#print axioms plane_slack
