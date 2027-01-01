module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Probability.Distributions.Cauchy

/-!
# Standard Cauchy characteristic function

The Fourier convention uses cycles per unit. Taking the transform of
`exp (−2π |x|)` gives the standard Cauchy density directly. Inversion at
`u / (2π)` then gives the characteristic function for angular frequency `u`.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open Real MeasureTheory ProbabilityTheory Set
open Complex (I)
open scoped FourierTransform ENNReal

private def profile (x : ℝ) : ℂ := ↑(Real.exp (-(2 * π) * |x|))

private def oscillatory (w x : ℝ) : ℂ :=
  Complex.exp (↑(-2 * π * x * w) * I) * profile x

/-- The two half-line integrals have conjugate denominators. -/
private theorem halfLines (w : ℝ) :
    Integrable (oscillatory w) ∧
    (∫ x : ℝ, oscillatory w x) = (cauchyPDFReal 0 1 w : ℂ) := by
  let a := (2 : ℂ) * π * (1 - w * I)
  let b := (2 : ℂ) * π * (1 + w * I)
  have ha : 0 < a.re := by simp [a, Complex.mul_re, Complex.mul_im, Real.pi_pos]
  have hb : 0 < b.re := by simp [b, Complex.mul_re, Complex.mul_im, Real.pi_pos]
  have hnb : (-b).re < 0 := by simpa using hb
  have hl : EqOn (oscillatory w) (fun x : ℝ => Complex.exp (a * x)) (Iic 0) := by
    intro x hx
    rw [oscillatory, profile, abs_of_nonpos (mem_Iic.mp hx), Complex.ofReal_exp, ← Complex.exp_add]
    dsimp [a]
    congr 1
    push_cast
    ring
  have hr : EqOn (oscillatory w) (fun x : ℝ => Complex.exp (-b * x)) (Ioi 0) := by
    intro x hx
    rw [oscillatory, profile, abs_of_pos (mem_Ioi.mp hx), Complex.ofReal_exp, ← Complex.exp_add]
    dsimp [b]
    congr 1
    push_cast
    ring
  have hint : Integrable (oscillatory w) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact ((integrableOn_exp_mul_complex_Iic ha 0).congr_fun hl.symm measurableSet_Iic).union
      ((integrableOn_exp_mul_complex_Ioi hnb 0).congr_fun hr.symm measurableSet_Ioi)
  refine ⟨hint, ?_⟩
  rw [← integral_add_compl measurableSet_Iic hint, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl, setIntegral_congr_fun measurableSet_Ioi hr,
    integral_exp_mul_complex_Iic ha, integral_exp_mul_complex_Ioi hnb,
    Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
  have ha₀ : a ≠ 0 := fun h => by simp [h] at ha
  have hb₀ : b ≠ 0 := fun h => by simp [h] at hb
  have hab : a * b = (2 * (π : ℂ)) ^ 2 * ((w : ℂ) ^ 2 + 1) := by
    dsimp [a, b]
    rw [mul_mul_mul_comm, ← sq, mul_comm (1 - w * I), ← sq_sub_sq,
      mul_pow (w : ℂ), Complex.I_sq]
    ring
  have hsum : b + a = 4 * (π : ℂ) := by dsimp [a, b]; ring
  rw [div_add_div _ _ ha₀ hb₀, one_mul, mul_one, hab, hsum]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [cauchyPDFReal, div_eq_mul_inv, pow_two]
  field_simp
  norm_num

/-- Fourier inversion recovers the profile at every real argument. -/
private theorem invertProfile (t : ℝ) :
    𝓕⁻ (fun w : ℝ => (cauchyPDFReal 0 1 w : ℂ)) t = profile t := by
  have he : oscillatory 0 = profile := by funext x; simp [oscillatory]
  have hf : Integrable profile := he ▸ (halfLines 0).1
  have hF : 𝓕 profile = fun w : ℝ => (cauchyPDFReal 0 1 w : ℂ) := by
    funext w
    rw [fourier_real_eq_integral_exp_smul]
    exact (halfLines w).2
  have hi : Integrable (𝓕 profile) := by
    rw [hF]
    exact (integrable_cauchyPDFReal 0 (γ := 1)).ofReal
  have hc : Continuous profile := by unfold profile; fun_prop
  rw [← hF]
  exact hf.fourierInv_fourier_eq hi hc.continuousAt

/-- Averaging the complex phase over a standard Cauchy variable gives `exp (−|u|)`. -/
theorem cauchy_aux (u : ℝ) :
    (∫ v : ℝ, Complex.exp (I * (v : ℂ) * (u : ℂ)) ∂cauchyMeasure 0 1) =
      (Real.exp (-|u|) : ℂ) := by
  have hp : 0 < 2 * π := by positivity
  have hu : profile (u / (2 * π)) = (Real.exp (-|u|) : ℂ) := by
    rw [profile, abs_div, abs_of_pos hp, neg_mul, mul_div_cancel₀ _ hp.ne']
  rw [← hu, ← invertProfile, fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul,
    cauchyMeasure_of_scale_ne_zero _ one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with v
  rw [cauchyPDF_def, ENNReal.toReal_ofReal (cauchyPDF_pos 0 one_ne_zero v).le,
    Complex.real_smul, smul_eq_mul, mul_comm]
  congr 2
  rw [show -2 * π * v * -(u / (2 * π)) = v * u by field_simp]
  push_cast
  ring

end CalendarLaw
