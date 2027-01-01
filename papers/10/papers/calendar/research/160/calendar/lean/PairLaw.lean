module

public import GaussianPair
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The transform of an independent standard Gaussian pair
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open Real MeasureTheory ProbabilityTheory

/-- Independent standard normal coordinates for one principal pair. -/
def pairMeasure : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance pairProb : IsProbabilityMeasure pairMeasure := by
  unfold pairMeasure
  infer_instance

/-- Half the sum of the two projected squares. -/
def centre (c : ℝ) (p : ℝ × ℝ) : ℝ := ((1 + c) * p.1 ^ 2 + (1 - c) * p.2 ^ 2) / 2

/-- Half the signed difference of the two projected squares. -/
def offset (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (1 - c ^ 2) * p.1 * p.2

theorem centre_nonneg {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    0 ≤ centre c p := by
  have hc₀ := hc.1
  have hc₁ : 0 ≤ 1 - c := sub_nonneg.mpr hc.2
  unfold centre
  positivity

/-- Combine the two standard normal densities with the conditional exponential. -/
private theorem pairDensity (x y s c v : ℝ) :
    (gaussianPDFReal 0 1 x : ℂ) * ((gaussianPDFReal 0 1 y : ℂ) *
      Complex.exp (↑(-s * centre c (x, y)) + Complex.I * (v : ℂ) * ↑(s * offset c (x, y)))) =
    (↑((2 * π)⁻¹) : ℂ) *
      Complex.exp (↑((-(1 + s * (1 + c)) * x ^ 2 - (1 + s * (1 - c)) * y ^ 2) / 2 : ℝ) +
        Complex.I * ↑(s * v * √(1 - c ^ 2) * x * y : ℝ)) := by
  have hconst : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hmul (a b d e : ℂ) : a * b * (a * d * e) = (a * a) * (b * d * e) := by ring
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hmul, ← Complex.ofReal_mul, hconst, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [centre, offset]
  push_cast
  ring

/-- Gaussian factor conditional on a fixed real value of the auxiliary variable. -/
theorem pair_factor {c s : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hs : 0 < s) (v : ℝ) :
    (∫ p, Complex.exp (↑(-s * centre c p) + Complex.I * (v : ℂ) * ↑(s * offset c p))
      ∂pairMeasure) = ↑(1 / Real.sqrt (1 + 2 * s + (1 - c ^ 2) * s ^ 2 * (1 + v ^ 2)) : ℝ) := by
  have hi : Integrable (fun p => Complex.exp (↑(-s * centre c p) +
      Complex.I * (v : ℂ) * ↑(s * offset c p))) pairMeasure := by
    refine Integrable.of_bound (by unfold centre offset; fun_prop) 1 (ae_of_all _ ?_)
    intro p
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simpa [Complex.mul_re, Complex.mul_im] using
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (centre_nonneg hc p)
  rw [pairMeasure, integral_prod _ hi, one_div, ← gaussianPair hs hc v]
  simp_rw [integral_gaussianReal_eq_integral_smul one_ne_zero, Complex.real_smul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  exact pairDensity x y s c v

end CalendarLaw
