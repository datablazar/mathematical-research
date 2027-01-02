import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Resample

/-! A nonzero integer frequency sends the independent circle coordinates to
uniform measure modulo 2π. All integrals use bounded measurable observables. -/

open MeasureTheory Set
noncomputable section
namespace Concentration

/-- Uniform probability on the angle interval. -/
def circle : Measure ℝ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Icc (-Real.pi) Real.pi)

instance circle_probability : IsProbabilityMeasure circle where
  measure_univ := by
    rw [circle, smul_apply, Measure.restrict_apply_univ, smul_eq_mul, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity), sub_neg_eq_add, ← two_mul,
      one_div, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

theorem integral_circle (f : ℝ → ℝ) :
    (∫ t, f t ∂circle) = (∫ t in -Real.pi..Real.pi, f t) / (2 * Real.pi) := by
  rw [circle, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    smul_eq_mul]
  ring

/-- Winding an integer number of times, in either direction and with any offset,
does not change a periodic average. -/
theorem circle_affine {n : ℤ} (hn : n ≠ 0) (a : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (per : Function.Periodic g (2 * Real.pi)) {B : ℝ} (bound : ∀ t, |g t| ≤ B) :
    (∫ t, g ((n : ℝ) * t + a) ∂circle) =
      (∫ t in -Real.pi..Real.pi, g t) / (2 * Real.pi) := by
  have hInt (x y : ℝ) : IntervalIntegrable g volume x y := by
    apply (intervalIntegrable_const (c := B)).mono_fun' hg.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using bound t
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have span : (n : ℝ) * Real.pi + a =
      (n : ℝ) * -Real.pi + a + n • (2 * Real.pi) := by rw [zsmul_eq_mul]; ring
  rw [integral_circle, intervalIntegral.integral_comp_mul_add g hn', span,
    per.intervalIntegral_add_zsmul_eq n _ hInt,
    per.intervalIntegral_add_eq _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring,
    smul_eq_mul, zsmul_eq_mul, inv_mul_cancel_left₀ hn']

variable {ι : Type*} [Fintype ι]

def phase (k : ι → ℤ) (x : ι → ℝ) : ℝ := ∑ i, (k i : ℝ) * x i

theorem measurable_phase (k : ι → ℤ) : Measurable (phase k) := by
  unfold phase
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

theorem phase_update [DecidableEq ι] (k : ι → ℤ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    phase k (Function.update x i t) =
      (k i : ℝ) * t + ∑ j ∈ Finset.univ.erase i, (k j : ℝ) * x j := by
  unfold phase
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Integer phases have uniform law against all bounded measurable periodic tests.
One coordinate with nonzero coefficient suffices, without any primitivity condition. -/
theorem phase_law [DecidableEq ι] [Nonempty ι] {k : ι → ℤ}
    (hk : k ≠ 0) {g : ℝ → ℝ} (hg : Measurable g)
    (per : Function.Periodic g (2 * Real.pi)) {B : ℝ} (bound : ∀ t, |g t| ≤ B) :
    (∫ x, g (phase k x) ∂iid ι circle) =
      (∫ t in -Real.pi..Real.pi, g t) / (2 * Real.pi) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hf : Integrable (fun x => g (phase k x)) (iid ι circle) := by
    apply (integrable_const B).mono' (hg.comp (measurable_phase k)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using bound (phase k x)
  rw [resample circle i hf]
  simp_rw [phase_update, circle_affine (n := k i) hi _ hg per bound]
  simp

end Concentration
#print axioms Concentration.phase_law
