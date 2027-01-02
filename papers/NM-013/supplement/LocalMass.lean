import Fejer

/-! Single-coordinate estimate in the line argument. A lower mass bound
on closed subintervals of [-3,3] suffices. In particular, it follows
from an almost everywhere lower bound on a Lebesgue density. -/
open MeasureTheory Real Finset
open scoped ENNReal
noncomputable section
namespace Concentration

def LocalMass (μ : Measure ℝ) (c : ℝ) : Prop :=
  ∀ a b : ℝ, -3 ≤ a → a ≤ b → b ≤ 3 → c * (b-a) ≤ μ.real (Set.Icc a b)

theorem localMass_of_density {μ : Measure ℝ} [IsFiniteMeasure μ] {c : ℝ}
    {f : ℝ → ℝ≥0∞} (hc : 0 ≤ c) (hμ : μ = volume.withDensity f)
    (hf : ∀ᵐ z ∂volume.restrict (Set.Icc (-3 : ℝ) 3), ENNReal.ofReal c ≤ f z) :
    LocalMass μ c := by
  intro a b ha hab hb
  have low : ENNReal.ofReal c * ENNReal.ofReal (b-a) ≤ μ (Set.Icc a b) := by
    rw [hμ,withDensity_apply _ measurableSet_Icc]
    have h : (∫⁻ _ in Set.Icc a b, ENNReal.ofReal c) ≤ ∫⁻ z in Set.Icc a b, f z :=
      lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ha hb) hf)
    rwa [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc] at h
  have h := ENNReal.toReal_mono (measure_ne_top _ _) low
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h

theorem fejer_bound (M : ℕ) (t : ℝ) : |fejer M t| ≤ (M : ℝ) := by
  rw [abs_of_nonneg (positive M t)]
  rcases M.eq_zero_or_pos with h | h
  · simp [h,fejer]
  have hM : 0 < (M : ℝ) := by exact_mod_cast h
  apply (div_le_iff₀ hM).mpr
  calc
    _ ≤ ∑ _i ∈ range M, ∑ _j ∈ range M, (1 : ℝ) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => cos_le_one _
    _ = _ := by simp

theorem fejer_periodic (M : ℕ) : Function.Periodic (fejer M) (2*Real.pi) := by
  intro t
  have e (i j : ℕ) :
      cos (((i : ℝ)-j)*(t+2*π)) = cos (((i : ℝ)-j)*t) := by
    rw [mul_add]
    simpa only [Int.cast_sub,Int.cast_natCast] using
      cos_add_int_mul_two_pi (((i : ℝ)-j)*t) ((i : ℤ)-j)
  simp only [fejer,e]

theorem fejer_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (M : ℕ) {g : Ω → ℝ} (hg : AEMeasurable g μ) :
    Integrable (fun z => fejer M (g z)) μ := by
  apply (integrable_const (M : ℝ)).mono' ((continuous M).measurable.comp_aemeasurable hg).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact fejer_bound M (g z)

/-- The central interval has radius 1/(M |a|) at most one, so it lies
inside [-3,3] for either sign of the coefficient a. -/
theorem single_average {M : ℕ} {u a c : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hm : 0 < M) (hc : 0 < c) (hl : LocalMass μ c) (hr : 1/(M:ℝ) ≤ |a|)
    (hu : |u| ≤ 2*|a|) : c / |a| ≤ ∫ z, fejer M (u - a*z) ∂μ := by
  have hM : 0 < (M : ℝ) := by exact_mod_cast hm
  have ha : 0 < |a| := (one_div_pos.mpr hM).trans_le hr
  have hne : a ≠ 0 := abs_pos.mp ha
  let x := u/a
  let r := (1/(M:ℝ))/|a|
  have centre : |x| ≤ 2 := by
    rw [show x = u/a from rfl,abs_div]
    exact (div_le_iff₀ ha).mpr hu
  have small : r ≤ 1 := (div_le_one ha).mpr hr
  have rad : 0 < r := div_pos (one_div_pos.mpr hM) ha
  have mass := hl (x-r) (x+r) (by linarith [(abs_le.mp centre).1])
    (by linarith) (by linarith [(abs_le.mp centre).2])
  have major :
      (Set.Icc (x-r) (x+r)).indicator (fun _ => (M : ℝ)/2) ≤
        fun z => fejer M (u - a*z) := by
    apply Set.indicator_le' _ (fun _ _ => positive M _)
    rintro z ⟨left,right⟩
    have h : |x-z| ≤ r := abs_le.mpr ⟨by linarith,by linarith⟩
    apply central M hm
    rw [show u - a*z = a*(x-z) by rw [mul_sub,mul_div_cancel₀ _ hne],abs_mul]
    exact (mul_le_mul_of_nonneg_left h ha.le).trans_eq (mul_div_cancel₀ _ ha.ne')
  have integ : Integrable (fun z => fejer M (u - a*z)) μ :=
    fejer_integrable M (by fun_prop)
  calc
    c / |a| = c * ((x+r)-(x-r)) * ((M : ℝ)/2) := by
      unfold r
      field_simp
      ring
    _ ≤ μ.real (Set.Icc (x-r) (x+r)) * ((M : ℝ)/2) :=
      mul_le_mul_of_nonneg_right mass (by positivity)
    _ = ∫ z, (Set.Icc (x-r) (x+r)).indicator (fun _ => (M : ℝ)/2) z ∂μ := by
      rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul]
    _ ≤ _ := integral_mono ((integrable_const _).indicator measurableSet_Icc) integ major

end Concentration
#print axioms Concentration.localMass_of_density
#print axioms Concentration.fejer_bound
#print axioms Concentration.fejer_periodic
#print axioms Concentration.single_average
