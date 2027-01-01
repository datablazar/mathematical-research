module

public import Principal
public import CauchyAux
public import FactorList

/-!
# Identification from the law of the Gaussian maximum

The shared integration variable is outside the product of the pair
transforms. The final recovery statement makes no assumption about
distinct angles, interior angles or the location of the intersections.
-/
@[expose] public section
noncomputable section
namespace CalendarLaw
open MeasureTheory ProbabilityTheory

variable {k : ℕ} {a b : Fin k → ℝ}

theorem conditional_factor (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : 0 < s) (v : ℝ) :
    (∫ x, wave a s x v ∂source k) =
      ↑((1 / Real.sqrt (1+2*s))^k * kernel (spectrum (List.ofFn a)) s v : ℝ) := by
  have eq := integral_fintype_prod_eq_prod (E := fun _ : Fin k => ℝ × ℝ)
    (μ := fun _ => pairMeasure) (fun i p => Complex.exp
      (↑(-s * centre (a i) p) + Complex.I * (v : ℂ) * ↑(s * offset (a i) p)))
  simp_rw [wave_product, source, eq, fun i => pair_factor (ha i) hs v]
  rw [← Complex.ofReal_prod, factor_list ha hs v]

theorem transform (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s) :
    (∫ z, Real.exp (-s*z) ∂maximumLaw a) =
      (1 / Real.sqrt (1+2*s))^k * mixture (cauchyMeasure 0 1) (spectrum (List.ofFn a)) s := by
  apply Complex.ofReal_injective
  rw [mixture_identity cauchy_aux ha hs]
  simp_rw [conditional_factor ha hs]
  rw [integral_complex_ofReal, integral_const_mul, mixture]

/-- This injectivity step works for any common auxiliary probability law. -/
theorem recover_from_mixture {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c b : List ℝ} (hc : Valid c) (hb : Valid b) (hl : c.length = b.length)
    (he : ∀ s : ℝ, 0 < s → mixture μ (spectrum c) s = mixture μ (spectrum b) s) :
    c.Perm b :=
  recover hc hb hl (polynomial_eq (fun _ hx => spectrum_pos hc hx)
    (fun _ hx => spectrum_pos hb hx) he)

/-- Full law of the larger energy, for independent principal pairs. -/
theorem identify (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, b i ∈ Set.Icc (0:ℝ) 1)
    (hlaw : maximumLaw a = maximumLaw b) : (List.ofFn a).Perm (List.ofFn b) := by
  apply recover_from_mixture (μ := cauchyMeasure 0 1)
    (valid_ofFn ha) (valid_ofFn hb) (by simp)
  intro s hs
  apply mul_left_cancel₀ (show (1 / Real.sqrt (1+2*s))^k ≠ 0 by positivity)
  rw [← transform ha hs, ← transform hb hs, hlaw]

end CalendarLaw
