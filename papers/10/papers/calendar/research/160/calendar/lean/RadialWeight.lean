module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Radial density of the standard Gaussian

Identify the measure by its characteristic function. The Gaussian Fourier
integral holds also in dimension zero. Evaluation at frequency zero checks
the mass of the proposed density before invoking uniqueness.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open Real MeasureTheory ProbabilityTheory
open Complex (I)
open scoped ENNReal RealInnerProductSpace

/-- Density relative to Euclidean volume, evaluated at distance `r` from the origin. -/
def weight (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * π) ^ ((d : ℝ) / 2))⁻¹ * Real.exp (-(1 / 2) * r ^ 2))

theorem weight_measurable (d : ℕ) : Measurable (weight d) := by
  unfold weight
  fun_prop

private theorem weight_charFun (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (volume.withDensity fun x : EuclideanSpace ℝ (Fin d) => weight d ‖x‖) t =
      Complex.exp (-(‖t‖ : ℂ) ^ 2 / 2) := by
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => weight d ‖x‖) :=
    (weight_measurable d).comp measurable_norm
  let Z : ℝ := (2 * π) ^ ((d : ℝ) / 2)
  have hZ : 0 < Z := by unfold Z; positivity
  have he (x : EuclideanSpace ℝ (Fin d)) :
      (weight d ‖x‖).toReal • Complex.exp (↑⟪x, t⟫ * I) =
        (Z : ℂ)⁻¹ * Complex.exp (-(1 / 2 : ℂ) * ‖x‖ ^ 2 + I * ↑⟪t, x⟫) := by
    rw [weight, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add, real_inner_comm t,
      mul_comm _ I]
    push_cast
    rfl
  have hb : 0 < (1 / 2 : ℂ).re := by norm_num
  have hc : ((π : ℂ) / (1 / 2)) ^ ((d : ℂ) / 2) = (Z : ℂ) := by
    unfold Z
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb I t,
    finrank_euclideanSpace_fin, hc, ← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hZ.ne'), one_mul, Complex.I_sq]
  congr 1
  ring

/-- The standard Gaussian is a radial reweighting of Lebesgue measure. -/
theorem radial_weight (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) => weight d ‖x‖) := by
  let ρ := volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) => weight d ‖x‖)
  have h : charFun ρ = charFun (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    funext t
    exact (weight_charFun d t).trans (charFun_stdGaussian t).symm
  have : IsProbabilityMeasure ρ := by
    rw [isProbabilityMeasure_iff_real, ← Complex.ofReal_inj, ← charFun_zero, h]
    simp
  exact (Measure.ext_of_charFun h).symm

end CalendarLaw
