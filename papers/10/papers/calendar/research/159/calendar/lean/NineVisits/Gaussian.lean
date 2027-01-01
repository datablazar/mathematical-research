import NineVisits.Separation
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
Full support and rotational invariance supply the probability argument at
one threshold. No formula for the marginal distribution is needed.
-/

noncomputable section
namespace NineVisits
open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

section Gaussian
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem plane_rotation (P Q : Submodule ℝ V) (h : finrank ℝ P = finrank ℝ Q) :
    ∃ U : V ≃ₗᵢ[ℝ] V, P.map (U.toLinearEquiv : V →ₗ[ℝ] V) = Q := by
  let L : P ≃ₗᵢ[ℝ] Q := (stdOrthonormalBasis ℝ P).repr.trans
    ((stdOrthonormalBasis ℝ Q).reindex (finCongr h.symm)).repr.symm
  let f := Q.subtypeₗᵢ.comp L.toLinearIsometry
  let U := f.extend.toLinearIsometryEquiv rfl
  have extend (x : P) : U x = (L x : V) := f.extend_apply x
  refine ⟨U, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change U x ∈ Q
    rw [show U x = _ from extend ⟨x,hx⟩]
    exact Subtype.coe_prop _
  · intro hy
    obtain ⟨x, hx⟩ := L.surjective ⟨y, hy⟩
    exact ⟨x, x.property, (extend x).trans (congrArg Subtype.val hx)⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem same_marginal (P Q : Submodule ℝ V) (h : finrank ℝ P = finrank ℝ Q) :
    (stdGaussian V).real (hit Q) = (stdGaussian V).real (hit P) := by
  obtain ⟨U, hU⟩ := plane_rotation P Q h
  have he : U ⁻¹' (hit Q) = hit P := by
    subst Q
    ext x
    rw [Set.mem_preimage, hit_iff, hit_iff, Submodule.starProjection_map_apply]
    simp
  rw [Measure.real_def, Measure.real_def, ← stdGaussian_map U,
    Measure.map_apply U.continuous.measurable (hit_open Q).measurableSet, he, stdGaussian_map]

theorem full_support : (stdGaussian V).IsOpenPosMeasure := by
  let b := stdOrthonormalBasis ℝ V
  have : (gaussianReal 0 1).IsOpenPosMeasure := by
    constructor
    intro s hs hne hzero
    exact hs.measure_ne_zero volume hne (gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  apply Continuous.isOpenPosMeasure_map (by fun_prop)
  intro x
  exact ⟨fun i => b.repr x i, b.sum_repr x⟩

theorem standard_no_zero (x : V) (hx : 0 < ‖x‖^2) : (stdGaussian V) {0} = 0 := by
  let L : StrongDual ℝ V := innerSL ℝ x
  have hn : L ≠ 0 := by
    intro h
    have he : ⟪x,x⟫ = 0 := by
      change L x = 0
      rw [h]
      rfl
    exact (ne_of_gt hx) ((real_inner_self_eq_norm_sq x).symm.trans he)
  have hv : (‖L‖ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h0 : ((stdGaussian V).map L) {0} = 0 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, measure_singleton]
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at h0
  exact measure_mono_null (Set.singleton_subset_iff.mpr (show L 0 = 0 from map_zero _)) h0

/-- A Gaussian orthogonally projected into a subspace is standard there. -/
theorem gaussian_projection (S : Submodule ℝ V) :
    (stdGaussian V).map S.orthogonalProjectionOnto = stdGaussian S := by
  apply Measure.ext_of_charFun
  funext y
  calc
    _ = charFun (stdGaussian V) (y : V) := by
      rw [charFun_apply, charFun_apply, integral_map
        S.orthogonalProjectionOnto.continuous.measurable.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards with x
      rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr
          y.property]
    _ = _ := by rw [charFun_stdGaussian, charFun_stdGaussian]; rfl

end Gaussian

def eitherHit (t : Dates) : Set H := hit (fit t (1/4)) ∪ hit (fit t (1/3))

theorem positive_joint_D :
    0 < (stdGaussian H).real (hit (fit D (1/4)) ∩ hit (fit D (1/3))) := by
  have : (stdGaussian H).IsOpenPosMeasure := full_support
  exact ENNReal.toReal_pos (((hit_open _).inter (hit_open _)).measure_ne_zero _
    ⟨witness, joint_D.2⟩) (measure_ne_top _ _)

theorem strict_centered :
    (stdGaussian H).real (eitherHit D) < (stdGaussian H).real (eitherHit C) := by
  obtain ⟨h1, h2, h3, h4⟩ := ranks
  have he := measureReal_union_add_inter (μ := stdGaussian H)
    (s := hit (fit D (1/4))) (hit_open (fit D (1/3))).measurableSet
  have eq1 := same_marginal _ _ (h1.trans h3.symm)
  have eq2 := same_marginal _ _ (h2.trans h4.symm)
  rw [eq1, eq2] at he
  rw [eitherHit, eitherHit, measureReal_union disjoint_C (hit_open _).measurableSet]
  exact lt_of_lt_of_eq (lt_add_of_pos_right _ positive_joint_D) he

end NineVisits
