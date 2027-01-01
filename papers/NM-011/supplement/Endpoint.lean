import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Analytic steps in Sections 3 and 4. Uniform Taylor expansion,
the construction of the cutoff functions, and the scale estimates
for their derivatives are inputs, not conclusions of this file. -/
open Filter Topology
namespace Division

/-- A normalized Taylor remainder on one group, including equality of the
available regularity and the score. Here e is the little-oh factor and
S is the weighted tail of the exponent differences. -/
theorem taylor_edge (k D w S : ℝ) (hw : 0 < w) (score : D + S/w ≤ k)
    (e : ℝ → ℝ) (he : Tendsto e (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t : ℝ => e t * t^((k-D)*w) / t^S) (𝓝[>] 0) (𝓝 0) := by
  have he' : 0 ≤ (k-D)*w - S := sub_nonneg.mpr
    ((div_le_iff₀ hw).mp (by linarith : S/w ≤ k-D))
  have hc := (Real.continuous_rpow_const he').continuousAt (x := 0)
  have hlim := he.mul (hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto)
  rw [zero_mul] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_sub (show 0 < t from ht), mul_div_assoc]

/-- At fractional regularity the score must be strictly smaller when one
uses only an O bound. The bounded multiplier need not have a limit. -/
theorem taylor_strict (p D w S C : ℝ) (hw : 0 < w) (score : D + S/w < p)
    (e : ℝ → ℝ) (he : ∀ᶠ t in 𝓝[>] (0:ℝ), |e t| ≤ C) :
    Tendsto (fun t : ℝ => e t * t^((p-D)*w) / t^S) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < (p-D)*w - S := sub_pos.mpr
    ((div_lt_iff₀ hw).mp (by linarith : S/w < p-D))
  have hc := (Real.continuous_rpow_const hp.le).continuousAt (x := 0)
  have hl : Tendsto (fun t : ℝ => C*t^((p-D)*w-S)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto).const_mul C
  apply squeeze_zero_norm' _ hl
  filter_upwards [he, self_mem_nhdsWithin] with t ht ht0
  have h : 0 < t := ht0
  rw [Real.norm_eq_abs, mul_div_assoc, ← Real.rpow_sub h, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos h _)]
  exact mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg h.le _)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On the face h=0, lower-order derivatives really differentiate to zero.
For h=|x_i| at such a point we have h(y) ≤ ‖y-x‖. -/
theorem face_derivative {f : E → F} {x : E} {p K : ℝ} (hp : 1 < p)
    (zero : f x = 0)
    (bound : ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ K * ‖y-x‖^p) :
    HasFDerivAt f (0 : E →L[ℝ] F) x := by
  have hr : 0 < p-1 := sub_pos.mpr hp
  have hc : ContinuousAt (fun y : E => K * ‖y-x‖^(p-1)) x :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).norm.rpow_const
      (Or.inr hr.le))
  have ht : Tendsto (fun y : E => K * ‖y-x‖^(p-1)) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow hr.ne'] using hc.tendsto
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [bound, ht.eventually (gt_mem_nhds hε)] with y hy small
  simp [zero]
  refine hy.trans ?_
  have eq : ‖y-x‖^p = ‖y-x‖^(p-1) * ‖y-x‖ := by
    rw [← Real.rpow_add_one' (norm_nonneg _) (by linarith : p-1+1 ≠ 0), sub_add_cancel]
  rw [eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt small) (norm_nonneg _)

/-- The Hölder endpoint, including exponent one. h can be any nonnegative
1-Lipschitz scale. No derivative is assumed on the zero set of h. -/
theorem holder_from_scale {s : Set E} (hs : Convex ℝ s) {h : E → ℝ}
    (hn : ∀ z ∈ s, 0 ≤ h z) (hl : ∀ z ∈ s, ∀ w ∈ s, h z - h w ≤ ‖z-w‖)
    {f : E → F} {K a : ℝ} (hk : 0 ≤ K) (ha : 0 < a) (ha1 : a ≤ 1)
    (size : ∀ z ∈ s, ‖f z‖ ≤ K*(h z)^a)
    (der : ∀ z ∈ s, 0 < h z →
      DifferentiableAt ℝ f z ∧ ‖fderiv ℝ f z‖ ≤ K*(h z)^(a-1))
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x‖ ≤ (K + 2*K*(3:ℝ)^a) * ‖y-x‖^a := by
  let d := ‖y-x‖
  have hd : 0 ≤ d := norm_nonneg _
  by_cases small : h x ≤ 2*d
  · have hy' : h y ≤ 3*d := by linarith [show h y - h x ≤ d from hl y hy x hx]
    have hx' : h x ≤ 3*d := by linarith
    have major (z : E) (hz : z ∈ s) (hz' : h z ≤ 3*d) :
        ‖f z‖ ≤ K*((3:ℝ)^a*d^a) := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hd]
      exact (size z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hn z hz) hz' ha.le) hk)
    refine (norm_sub_le _ _).trans ((add_le_add (major y hy hy') (major x hx hx')).trans ?_)
    change K*(3^a*d^a) + K*(3^a*d^a) ≤ (K+2*K*3^a)*d^a
    linarith only [mul_nonneg hk (Real.rpow_nonneg hd a)]
  · rcases hd.eq_or_lt with h0 | hd'
    · have e : y = x := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
      rw [e, sub_self, sub_self, norm_zero, norm_zero, Real.zero_rpow ha.ne', mul_zero]
    have cv := hs.inter (convex_closedBall x d)
    have hlocal (z : E) (hz : z ∈ s ∩ Metric.closedBall x d) : d ≤ h z := by
      have zz := hl x hx z hz.1
      rw [norm_sub_rev] at zz
      have bz : ‖z-x‖ ≤ d := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
      linarith
    have bound (z : E) (hz : z ∈ s ∩ Metric.closedBall x d) :
        ‖fderiv ℝ f z‖ ≤ K * d^(a-1) :=
      (der z hz.1 (hd'.trans_le (hlocal z hz))).2.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hd' (hlocal z hz) (sub_nonpos.mpr ha1)) hk)
    have mv := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun z (hz : z ∈ s ∩ Metric.closedBall x d) => (der z hz.1 (hd'.trans_le (hlocal z hz))).1) bound
      (show x ∈ s ∩ Metric.closedBall x d from ⟨hx, Metric.mem_closedBall_self hd⟩)
      (show y ∈ s ∩ Metric.closedBall x d from ⟨hy, by simp [Metric.mem_closedBall,dist_eq_norm,d]⟩)
    refine mv.trans ?_
    change K*d^(a-1)*d ≤ (K+2*K*3^a)*d^a
    rw [mul_assoc, ← Real.rpow_add_one hd'.ne', sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Real.rpow_nonneg hd _)

end Division
#print axioms Division.taylor_edge
#print axioms Division.taylor_strict
#print axioms Division.face_derivative
#print axioms Division.holder_from_scale
