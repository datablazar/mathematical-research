import NineVisits.Gaussian

/-!
The input law is the product of nine ordinary Gaussian laws. With any common
mean and common positive variance, centring and scale invariance reduce the
experiment to the comparison on the mean-zero subspace.
-/

noncomputable section
namespace NineVisits
open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace

abbrev Observations := Fin 9 → ℝ

/-- The second argument is the variance. -/
def iid (m : ℝ) (v : ℝ≥0) : Measure Observations :=
  Measure.pi fun _ => gaussianReal m v

instance iid_probability (m : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (iid m v) := by
  unfold iid
  infer_instance

def residual (y : Observations) : H := center (WithLp.toLp 2 y)

def peak (t : Dates) (y : Observations) : ℝ :=
  max (power (fit t (1/4)) (residual y)) (power (fit t (1/3)) (residual y))

def falseAlarm (t : Dates) (m : ℝ) (v : ℝ≥0) : ℝ :=
  (iid m v).real {y | 37/50 < peak t y}

theorem residual_continuous : Continuous residual :=
  center.continuous.comp (PiLp.continuous_toLp 2 _)

theorem remove_constant : center ones = 0 := by
  apply Subtype.ext
  ext i
  rw [centering]
  norm_num [ones]

theorem residual_affine (m σ : ℝ) (y : Observations) :
    residual (fun i => m + σ * y i) = σ • residual y := by
  have h : (WithLp.toLp 2 (fun i => m + σ * y i) : E) =
      m • ones + σ • (WithLp.toLp 2 y : E) := by
    ext i
    simp [ones]
  rw [residual, h, map_add, map_smul, map_smul, remove_constant, smul_zero, zero_add]
  rfl

theorem iid_affine (m : ℝ) (v : ℝ≥0) :
    (iid 0 1).map (fun y i => m + Real.sqrt v * y i) = iid m v := by
  have h : (gaussianReal 0 1).map (fun z => m + Real.sqrt v * z) = gaussianReal m v := by
    rw [show (fun z : ℝ => m + Real.sqrt v * z) =
        (fun z => m + z) ∘ (fun z => Real.sqrt v * z) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    exact congrArg (gaussianReal m) (NNReal.eq (Real.sq_sqrt v.val_nonneg))
  unfold iid
  rw [Measure.pi_map_pi (f := fun _ z => m + Real.sqrt v * z) (fun _ => by fun_prop)]
  simp only [h]

theorem residual_law (m : ℝ) (v : ℝ≥0) :
    (iid m v).map residual = (stdGaussian H).map (fun u => Real.sqrt v • u) := by
  have h : (iid 0 1).map residual = stdGaussian H := by
    rw [show residual = center ∘ WithLp.toLp 2 from rfl,
      ← Measure.map_map center.continuous.measurable (PiLp.continuous_toLp 2 _).measurable,
      iid, map_pi_eq_stdGaussian]
    exact gaussian_projection centered
  rw [← iid_affine, ← h,
    Measure.map_map residual_continuous.measurable (by fun_prop),
    Measure.map_map (by fun_prop) residual_continuous.measurable]
  exact congrArg (Measure.map · (iid 0 1)) (funext (residual_affine m (Real.sqrt v)))

theorem denominator_positive (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    ∀ᵐ y ∂iid m v, 0 < ‖residual y‖^2 := by
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hz : (iid m v) (residual ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply residual_continuous.measurable (measurableSet_singleton _),
      residual_law, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have he : (fun u : H => Real.sqrt v • u) ⁻¹' {0} = ({0} : Set H) := by
      ext u
      simp [hs]
    rw [he]
    exact standard_no_zero witness possible_D.1
  apply ae_iff.mpr
  refine measure_mono_null (fun y hy => ?_) hz
  change ¬ 0 < ‖residual y‖^2 at hy
  change residual y = 0
  by_contra h
  exact hy (by positivity)

/-- With zero input variance, the denominator instead vanishes almost surely. -/
theorem zero_variance_control (m : ℝ) : ∀ᵐ y ∂iid m 0, ‖residual y‖^2 = 0 := by
  rw [← iid_affine]
  refine (ae_map_iff (Measurable.aemeasurable (by fun_prop)) ?_).mpr ?_
  · have hc := residual_continuous
    exact measurableSet_eq_fun (by fun_prop) measurable_const
  · filter_upwards with y
    rw [residual_affine]
    simp

theorem power_smul (P : Submodule ℝ H) {σ : ℝ} (hσ : σ ≠ 0) (u : H) :
    power P (σ • u) = power P u := by
  rw [power, power, map_smul, norm_smul, norm_smul, mul_pow, mul_pow,
    mul_div_mul_left _ _ (by positivity)]

theorem falseAlarm_eq (t : Dates) (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    falseAlarm t m v = (stdGaussian H).real (eitherHit t) := by
  have h : {y | 37/50 < peak t y} = residual ⁻¹' (eitherHit t) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, peak, eitherHit, Set.mem_union, hit, lt_max_iff]
  have hs : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hm : MeasurableSet (eitherHit t) := ((hit_open _).union (hit_open _)).measurableSet
  have he : (fun u : H => Real.sqrt v • u) ⁻¹' (eitherHit t) = eitherHit t := by
    ext u
    simp only [Set.mem_preimage, eitherHit, Set.mem_union, hit, Set.mem_ofPred_eq, power_smul _ hs]
  rw [falseAlarm, h, Measure.real_def, ← Measure.map_apply residual_continuous.measurable hm,
    residual_law, Measure.map_apply (by fun_prop) hm, he]
  rfl

/-- Strict separation for independent normal observations, with any common
mean and any common positive variance. The threshold is fixed at 37/50. -/
theorem strict_iid (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    falseAlarm D m v < falseAlarm C m v := by
  rw [falseAlarm_eq D m v hv, falseAlarm_eq C m v hv]
  exact strict_centered

end NineVisits
