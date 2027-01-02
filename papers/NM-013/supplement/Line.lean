import Fejer
import Arc

/-! A line average as a mixture over the other displacements.
Lebesgue density on the real line is used before periodisation. -/
open MeasureTheory Set Filter
noncomputable section
namespace Concentration

def mixture (p : ℝ → ℝ) (ν : Measure ℝ) (r x : ℝ) :=
  ∫ z, p ((x-z)/r) / r ∂ν

def integrand (M : ℕ) (p : ℝ → ℝ) (ν : Measure ℝ) (r t y : ℝ) :=
  fejer M y * mixture p ν r (t-y)

theorem density {p : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r x c α B : ℝ} (hr : 0 < r) (hx : |x| ≤ 2*r) (hc : 0 < c)
    (mass : α ≤ ν.real (Icc (-r) r)) (cont : Continuous p)
    (range : ∀ z, 0 ≤ p z ∧ p z ≤ B) (low : ∀ z, |z| ≤ 3 → c ≤ p z) :
    α * c / r ≤ mixture p ν r x := by
  let f := fun z => p ((x-z)/r) / r
  have fi : Integrable f ν := by
    apply (integrable_const (B/r)).mono' (Continuous.aestronglyMeasurable (by unfold f; fun_prop))
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f z from div_nonneg (range _).1 hr.le)]
    exact div_le_div_of_nonneg_right (range _).2 hr.le
  have b (z : ℝ) (hz : z ∈ Icc (-r) r) : c / r ≤ f z := by
    apply div_le_div_of_nonneg_right _ hr.le
    apply low
    rw [abs_div,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    linarith only [(abs_sub _ _).trans (add_le_add hx (abs_le.mpr hz))]
  calc
    _ = α * (c/r) := by ring
    _ ≤ ν.real (Icc (-r) r) * (c/r) := mul_le_mul_of_nonneg_right mass (by positivity)
    _ = ∫ _z in Icc (-r) r, c/r ∂ν := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ z in Icc (-r) r, f z ∂ν :=
      setIntegral_mono_on (integrable_const _).integrableOn fi.integrableOn measurableSet_Icc b
    _ ≤ _ := setIntegral_le_integral fi (Eventually.of_forall fun _ => div_nonneg (range _).1 hr.le)

theorem lower {M : ℕ} {p : ℝ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r t c α K B : ℝ} (hm : 0 < M) (ht : 1/(M:ℝ) ≤ t) (hr : t ≤ r) (ub : r ≤ K*t)
    (hc : 0 < c) (ha : 0 < α) (mass : α ≤ ν.real (Icc (-r) r)) (cont : Continuous p)
    (range : ∀ z, 0 ≤ p z ∧ p z ≤ B) (low : ∀ z, |z| ≤ 3 → c ≤ p z)
    (int : Integrable (integrand M p ν r t)) :
    α*c/(K*t) ≤ ∫ y, integrand M p ν r t y := by
  have m : 0 < (M:ℝ) := by exact_mod_cast hm
  let h := 1/(M:ℝ)
  have pos : 0 < h := by unfold h; positivity
  have rpos := lt_of_lt_of_le pos (ht.trans hr)
  have b (y : ℝ) (hy : y ∈ Icc (-h) h) :
      (M:ℝ)/2 * (α*c/r) ≤ integrand M p ν r t y := by
    have a := abs_le.mpr hy
    exact mul_le_mul (central _ hm y a)
      (density rpos (arc_support _ _ _ _ ht hr a) hc mass cont range low)
      (by positivity) (positive M y)
  have nn : 0 ≤ᵐ[volume] integrand M p ν r t := by
    filter_upwards with y
    exact mul_nonneg (positive M y) (integral_nonneg fun _ => div_nonneg (range _).1 rpos.le)
  calc
    _ ≤ α*c/r := div_le_div_of_nonneg_left (by positivity) rpos ub
    _ = ∫ _y in Icc (-h) h, (M:ℝ)/2*(α*c/r) := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -h ≤ h),smul_eq_mul]
      unfold h
      field_simp
      ring
    _ ≤ ∫ y in Icc (-h) h, integrand M p ν r t y :=
      setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
        int.integrableOn measurableSet_Icc b
    _ ≤ _ := setIntegral_le_integral int nn

def Covers (M : ℕ) (K α : ℝ) (p f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (1/(M:ℝ)) (1/4), ∃ (r : ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧
    t ≤ r ∧ r ≤ K*t ∧ α ≤ ν.real (Icc (-r) r) ∧ Integrable (integrand M p ν r t) ∧
    (∫ y, integrand M p ν r t y) ≤ f t

theorem line_log {M : ℕ} {p f : ℝ → ℝ} {B K c α : ℝ}
    (hm : 4 ≤ M) (hc : 0 < c) (ha : 0 < α) (hk : 0 < K) (cont : Continuous p)
    (range : ∀ z, 0 ≤ p z ∧ p z ≤ B) (low : ∀ z, |z| ≤ 3 → c ≤ p z)
    (cov : Covers M K α p f) (int : IntervalIntegrable f volume (1/(M:ℝ)) (1/4)) :
    (α*c/K) * Real.log ((M:ℝ)/4) ≤ ∫ t in (1/(M:ℝ))..(1/4), f t := by
  have m : 4 ≤ (M:ℝ) := by exact_mod_cast hm
  have pos : 0 < (M:ℝ) := by linarith
  have le : 1/(M:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) m
  have pa : 0 < α*c/K := by positivity
  have h := arc_growth _ _ (by positivity : 0 < 1/(M:ℝ)) le (fun t => f t / (α*c/K))
    (int.div_const _) (by
      intro t ht
      obtain ⟨r,ν,hν,lo,hi,mass,ig,cf⟩ := cov t ht
      have a := (lower (by omega : 0 < M) ht.1 lo hi hc ha mass cont range low ig).trans cf
      apply (le_div_iff₀ pa).mpr
      rw [show t⁻¹ * (α*c/K) = α*c/(K*t) by ring]
      exact a)
  rw [intervalIntegral.integral_div,show (1:ℝ)/4 / (1/(M:ℝ)) = M/4 by field_simp] at h
  rw [mul_comm]
  exact (le_div_iff₀ pa).mp h

end Concentration
#print axioms Concentration.line_log
