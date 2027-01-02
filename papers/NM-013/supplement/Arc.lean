import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Set

-- If the smoothing scale covers t it also covers the shifted central arc.
theorem arc_support (t h r y : ℝ) (ht : h ≤ t) (hr : t ≤ r)
    (hy : |y| ≤ h) : |t-y| ≤ 2*r := by
  rw [abs_le] at hy ⊢
  constructor <;> linarith

-- A normalized integrable envelope that dominates 1/t on [a,b].
-- Apply with a=1/M, b=1/4. The convolution bound is a hypothesis.
theorem arc_growth (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Icc a b, x⁻¹ ≤ f x) :
    Real.log (b/a) ≤ ∫ x in a..b, f x := by
  have hz : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun hx => (not_le.mpr ha) hx.1
  rw [← integral_inv hz]
  exact intervalIntegral.integral_mono_on hab
    ((continuousOn_inv₀.mono (subset_compl_singleton_iff.mpr hz)).intervalIntegrable) hf h

#print axioms arc_support
#print axioms arc_growth
