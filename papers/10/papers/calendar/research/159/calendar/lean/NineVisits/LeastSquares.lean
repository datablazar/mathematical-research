import NineVisits.Law

/-!
Match the projection definition to the floating-mean least-squares formula.
Both infima are attained. Exclude a zero denominator in the pointwise
identity, then discharge this condition almost surely under the input law.
-/

noncomputable section
namespace NineVisits
open MeasureTheory Real
open scoped NNReal RealInnerProductSpace

def constantErrors (y : Observations) : Set ℝ :=
  Set.range fun a : ℝ => ∑ i, (y i - a)^2

def detrended (t : Dates) (f : ℝ) (y : Observations) (b c : ℝ) : Observations :=
  fun i => y i - (b * cos (2 * π * f * t i) + c * sin (2 * π * f * t i))

/-- All errors for unrestricted real intercept, cosine and sine coefficients. -/
def fittedErrors (t : Dates) (f : ℝ) (y : Observations) : Set ℝ :=
  {r | ∃ b c : ℝ, r ∈ constantErrors (detrended t f y b c)}

def leastSquares (t : Dates) (f : ℝ) (y : Observations) : ℝ :=
  1 - sInf (fittedErrors t f y) / sInf (constantErrors y)

theorem best_constant (y : Observations) :
    IsLeast (constantErrors y) (‖residual y‖^2) := by
  constructor
  · refine ⟨(∑ i, y i)/9, ?_⟩
    rw [residual, ← Submodule.norm_coe, EuclideanSpace.real_norm_sq_eq]
    simp only [centering]
  · rintro _ ⟨a, rfl⟩
    have h : ‖center (WithLp.toLp 2 y - a • ones)‖ ≤ ‖WithLp.toLp 2 y - a • ones‖ :=
      centered.norm_orthogonalProjectionOnto_apply_le _
    rw [map_sub, map_smul, remove_constant, smul_zero, sub_zero] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [ones]

private theorem residual_detrended (t : Dates) (f : ℝ) (y : Observations) (b c : ℝ) :
    residual (detrended t f y b c) = residual y -
      (b • center (samples t fun n => cos (2 * π * f * n)) +
       c • center (samples t fun n => sin (2 * π * f * n))) := by
  have e : (WithLp.toLp 2 (detrended t f y b c) : E) = WithLp.toLp 2 y -
      (b • samples t (fun n => cos (2 * π * f * n)) +
       c • samples t (fun n => sin (2 * π * f * n))) := by
    ext i
    rfl
  rw [residual, e, map_sub, map_add, map_smul, map_smul]
  rfl

section Projection
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem best_projection (P : Submodule ℝ V) (u w : V) (hw : w ∈ P) :
    ‖u - P.starProjection u‖^2 ≤ ‖u - w‖^2 := by
  have h := Pᗮ.norm_starProjection_apply_le (u - w)
  rw [Submodule.starProjection_orthogonal_val, map_sub,
    Submodule.starProjection_eq_self_iff.mpr hw, sub_sub_sub_cancel_right] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

private theorem explained_energy (P : Submodule ℝ V) (u : V) :
    ‖u - P.starProjection u‖^2 = ‖u‖^2 - ‖P.starProjection u‖^2 := by
  rw [norm_sub_sq_real, projection_identity]
  ring

end Projection

theorem best_fit (t : Dates) (f : ℝ) (y : Observations) :
    IsLeast (fittedErrors t f y) (‖residual y‖^2 - ‖(fit t f).starProjection (residual y)‖^2) := by
  rw [← explained_energy]
  constructor
  · obtain ⟨b, c, h⟩ := Submodule.mem_span_pair.mp
      ((fit t f).starProjection_apply_mem (residual y))
    refine ⟨b, c, ?_⟩
    have hm := (best_constant (detrended t f y b c)).1
    rw [residual_detrended, h] at hm
    exact hm
  · rintro r ⟨b, c, hr⟩
    have hm := (best_constant (detrended t f y b c)).2 hr
    rw [residual_detrended] at hm
    exact (best_projection (fit t f) _ _ (Submodule.mem_span_pair.mpr ⟨b, c, rfl⟩)).trans hm

theorem leastSquares_eq (t : Dates) (f : ℝ) (y : Observations) (hy : 0 < ‖residual y‖^2) :
    leastSquares t f y = power (fit t f) (residual y) := by
  rw [leastSquares, (best_fit t f y).csInf_eq, (best_constant y).csInf_eq,
    sub_div, div_self hy.ne', sub_sub_cancel, power]

theorem measurable_leastSquares (t : Dates) (f : ℝ) : Measurable (leastSquares t f) := by
  have e : leastSquares t f = fun y =>
      1 - (‖residual y‖^2 - ‖(fit t f).starProjection (residual y)‖^2) / ‖residual y‖^2 := by
    funext y
    rw [leastSquares, (best_constant y).csInf_eq, (best_fit t f y).csInf_eq]
  rw [e]
  have hc := residual_continuous
  fun_prop

theorem alarm_measurable (t : Dates) :
    MeasurableSet {y | 37/50 < max (leastSquares t (1/4) y) (leastSquares t (1/3) y)} :=
  measurableSet_lt measurable_const
    ((measurable_leastSquares _ _).max (measurable_leastSquares _ _))

def leastSquaresAlarm (t : Dates) (m : ℝ) (v : ℝ≥0) : ℝ :=
  (iid m v).real {y | 37/50 < max (leastSquares t (1/4) y) (leastSquares t (1/3) y)}

theorem leastSquaresAlarm_eq (t : Dates) (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    leastSquaresAlarm t m v = falseAlarm t m v := by
  apply measureReal_congr
  filter_upwards [denominator_positive m v hv] with y hy
  rw [leastSquares_eq _ _ _ hy, leastSquares_eq _ _ _ hy, peak]

theorem strict_leastSquares (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    leastSquaresAlarm D m v < leastSquaresAlarm C m v := by
  rw [leastSquaresAlarm_eq D m v hv, leastSquaresAlarm_eq C m v hv]
  exact strict_iid m v hv

end NineVisits
