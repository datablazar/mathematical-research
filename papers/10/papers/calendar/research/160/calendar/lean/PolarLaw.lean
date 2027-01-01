module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# From the sphere to radial measures

Normalize the angular measure from the polar decomposition of Euclidean
volume. At each positive radius a quadratic homogeneous observation is
a fixed multiple of its value on the sphere. Nonnegative test functions
allow arbitrary measurable radial weights, including infinite mass.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open MeasureTheory
open scoped ENNReal

/-- Uniform probability on the unit sphere in positive dimension. -/
def uniformSphere (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  (σ Set.univ)⁻¹ • σ

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "σ" => Measure.toSphere (volume : Measure E)

instance uniformSphere_isProbabilityMeasure : IsProbabilityMeasure (uniformSphere d) := by
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  exact isProbabilityMeasureSMul

theorem restore_sphere : σ Set.univ • uniformSphere d = σ := by
  have : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  unfold uniformSphere
  dsimp only
  rw [smul_smul, ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _), one_smul]

/-- Polar integration with the angular integral inside. The origin is null. -/
theorem polar_lintegral {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x) =
      ∫⁻ r : Set.Ioi (0 : ℝ), ∫⁻ x, f (r.val • x.val) ∂σ ∂Measure.volumeIoiPow (d - 1) := by
  let p := homeomorphUnitSphereProd E
  let g := fun z => f (p.symm z).val
  have hg : Measurable g := hf.comp (measurable_subtypeVal.comp p.symm.measurable)
  have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp
    (f := g) hg
  rw [lintegral_prod_symm' g hg] at h
  simp only [g, p, Homeomorph.symm_apply_apply] at h
  simp only [homeomorphUnitSphereProd_symm_apply_coe,
    finrank_euclideanSpace_fin] at h
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton] at h
  exact h

/-- Integrate a nonnegative test function under a radial pushforward.
The inner measure depends only on the angular law of the observation. -/
theorem radial_lintegral {F : E → ℝ} (hf : Measurable F)
    (hF : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r^2 * F x)
    {w φ : ℝ → ℝ≥0∞} (hw : Measurable w) (hφ : Measurable φ) :
    (∫⁻ z, φ z ∂(volume.withDensity (fun x => w ‖x‖)).map F) =
      ∫⁻ r : Set.Ioi (0 : ℝ), ∫⁻ y, w r.val * φ (r.val^2 * y)
        ∂((σ).map (fun x => F x.val)) ∂Measure.volumeIoiPow (d - 1) := by
  have hw' : Measurable (fun x : E => w ‖x‖) := hw.comp measurable_id.norm
  have hobs : Measurable (fun x => φ (F x)) := hφ.comp hf
  rw [lintegral_map hφ hf, lintegral_withDensity_eq_lintegral_mul _ hw' hobs,
    polar_lintegral (hw'.mul hobs)]
  apply lintegral_congr
  intro r
  have hr : 0 < r.val := r.property
  have hm : Measurable (fun y : ℝ => w r.val * φ (r.val^2 * y)) :=
    measurable_const.fun_mul (hφ.comp (measurable_const.fun_mul measurable_id))
  have hdir : Measurable (fun x : Metric.sphere (0 : E) 1 => F x.val) :=
    hf.comp measurable_subtypeVal
  rw [lintegral_map hm hdir]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, norm_eq_of_mem_sphere, mul_one, hF r.val hr]

/-- Equal laws on the unit sphere lift to equal laws under any measurable
radial density with respect to Euclidean volume. -/
theorem lift_radial {F G : E → ℝ} (hf : Measurable F) (hg : Measurable G)
    (hF : ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r^2 * F x)
    (hG : ∀ r : ℝ, 0 < r → ∀ x, G (r • x) = r^2 * G x)
    (hlaw : (uniformSphere d).map (fun x => F x.val) =
      (uniformSphere d).map (fun x => G x.val))
    (w : ℝ → ℝ≥0∞) (hw : Measurable w) :
    (volume.withDensity (fun x => w ‖x‖)).map F =
      (volume.withDensity (fun x => w ‖x‖)).map G := by
  have hσ : (σ).map (fun x => F x.val) = (σ).map (fun x => G x.val) := by
    have hdf : Measurable (fun x : Metric.sphere (0 : E) 1 => F x.val) :=
      hf.comp measurable_subtypeVal
    have hdg : Measurable (fun x : Metric.sphere (0 : E) 1 => G x.val) :=
      hg.comp measurable_subtypeVal
    rw [← restore_sphere, Measure.map_smul _ hdf.aemeasurable,
      Measure.map_smul _ hdg.aemeasurable, hlaw]
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  rw [radial_lintegral hf hF hw hφ, radial_lintegral hg hG hw hφ, hσ]

end CalendarLaw
