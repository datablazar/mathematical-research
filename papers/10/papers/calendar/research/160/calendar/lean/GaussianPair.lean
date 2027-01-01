module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian integral for a single principal pair

The real parameters are the Laplace variable `s`, the cosine `c`, and a fixed
value `v` of the auxiliary variable. The integral starts with the two independent
normal coordinates already chosen. Their probabilistic construction and the
law of the auxiliary variable are separate steps.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open Real MeasureTheory
open Complex (I)

/-- Express the complex Gaussian integral using the positive real square root. -/
private theorem gaussianLine {b : ℝ} (hb : 0 < b) (t d : ℂ) :
    (∫ y : ℝ, Complex.exp (-(↑(b / 2) : ℂ) * y ^ 2 + I * t * y + d)) =
      ↑(√(2 * π / b)) * Complex.exp (d - t ^ 2 / (2 * b)) := by
  have h : (-(↑(b / 2) : ℂ)).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    exact half_pos hb
  rw [integral_cexp_quadratic h, neg_neg]
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  · rw [mul_pow, Complex.I_sq]
    push_cast
    congr 2
    ring

/-- Cancel the two normalising constants after the one-dimensional integrations. -/
private theorem gaussianPrefactor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (2 * π)⁻¹ * (√(2 * π / b) * √(2 * π / (a + t ^ 2 / b))) =
      (√(a * b + t ^ 2))⁻¹ := by
  have h : b * (a + t ^ 2 / b) = a * b + t ^ 2 := by field_simp
  rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, h,
      Real.sqrt_div (by positivity), Real.sqrt_mul_self (by positivity)]
  have hpi : 2 * π ≠ 0 := by positivity
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

/-- Integrate first in `y`. The remaining real quadratic coefficient is `a + t²/b`. -/
private theorem gaussianPairAux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    (↑((2 * π)⁻¹) : ℂ) * (∫ x : ℝ, ∫ y : ℝ,
        Complex.exp (-(↑(b / 2) : ℂ) * y ^ 2 + I * (t * x : ℝ) * y + -(↑(a / 2) : ℂ) * x ^ 2)) =
      ↑((√(a * b + t ^ 2))⁻¹) := by
  let r := a + t ^ 2 / b
  have hr : 0 < r := by unfold r; positivity
  have hinner (x : ℝ) :
      -(↑(a / 2) : ℂ) * x ^ 2 - (↑(t * x) : ℂ) ^ 2 / (2 * b) =
        -(↑(r / 2) : ℂ) * x ^ 2 := by
    unfold r
    push_cast
    ring
  have houter : (∫ x : ℝ, Complex.exp (-(↑(r / 2) : ℂ) * x ^ 2)) = ↑(√(2 * π / r)) := by
    simpa using gaussianLine hr 0 0
  simp_rw [gaussianLine hb, hinner]
  rw [integral_const_mul, houter, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    gaussianPrefactor ha hb t]

/-- One principal pair, including unit cosine. Both standard normal densities are
absorbed into the exponential and the factor outside the integral. -/
theorem gaussianPair {s c : ℝ} (hs : 0 < s) (hc : c ∈ Set.Icc (0 : ℝ) 1) (v : ℝ) :
    (↑((2 * π)⁻¹) : ℂ) * (∫ x : ℝ, ∫ y : ℝ,
      Complex.exp (↑((-(1 + s * (1 + c)) * x ^ 2 - (1 + s * (1 - c)) * y ^ 2) / 2 : ℝ) +
        I * ↑(s * v * √(1 - c ^ 2) * x * y : ℝ))) =
    ↑((√(1 + 2 * s + (1 - c ^ 2) * s ^ 2 * (1 + v ^ 2)))⁻¹) := by
  have hc₀ := hc.1
  have hc₁ : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  have hc₂ : 0 ≤ 1 - c ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [sq, mul_one] using mul_self_le_mul_self hc₀ hc.2
  have ha : 0 < 1 + s * (1 + c) := by positivity
  have hb : 0 < 1 + s * (1 - c) := by positivity
  have hdet : (1 + s * (1 + c)) * (1 + s * (1 - c)) + (s * v * √(1 - c ^ 2)) ^ 2 =
      1 + 2 * s + (1 - c ^ 2) * s ^ 2 * (1 + v ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hc₂]
    ring
  rw [← hdet, ← gaussianPairAux ha hb]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  push_cast
  ring

end CalendarLaw
