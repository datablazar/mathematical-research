module

public import ProjectionInverse
public import Congruent
public import SphereRotation

/-! Equal principal lists give a simultaneous orthogonal change of
coordinates. This also recovers the entire joint law on the sphere. -/
@[expose] public section
noncomputable section

namespace CalendarLaw
open MeasureTheory Module
open scoped RealInnerProductSpace

variable {d k : ℕ}

def jointLaw (P Q : Plane d) : Measure (ℝ × ℝ) :=
  (uniformSphere d).map (fun x => (‖P.starProjection x.val‖^2, ‖Q.starProjection x.val‖^2))

private theorem same_projection {P R : Plane d} (p : OrthonormalBasis (Fin k) ℝ P)
    (r : OrthonormalBasis (Fin k) ℝ R) (U : Space d ≃ₗᵢ[ℝ] Space d)
    (h : ∀ i, U (p i) = (r i : Space d)) (x : Space d) :
    ‖P.starProjection x‖^2 = ‖R.starProjection (U x)‖^2 := by
  rw [← projection_energy p, ← projection_energy r]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h i, U.inner_map_map]

theorem joint_of_cosines [NeZero d] {P Q R S : Plane d}
    (hp : finrank ℝ P = k) (hq : finrank ℝ Q = k)
    (hr : finrank ℝ R = k) (hs : finrank ℝ S = k)
    (hc : cosines k P Q = cosines k R S) : jointLaw P Q = jointLaw R S := by
  obtain ⟨p,q,_,hpq⟩ := between_svd hp hq
  obtain ⟨r,s,_,hrs⟩ := between_svd hr hs
  obtain ⟨U, hu, hv⟩ := congruent_frames _ _ _ _
    (ambient_basis p) (ambient_basis q) (ambient_basis r) (ambient_basis s)
    (fun i j => by rw [hpq, hrs, hc])
  have hm : Measurable (fun x : Metric.sphere (0 : Space d) 1 =>
      (‖R.starProjection x.val‖^2, ‖S.starProjection x.val‖^2)) := by fun_prop
  have eq := Measure.map_map hm (measurable_onSphere U) (μ := uniformSphere d)
  rw [(rotate U).map_eq] at eq
  unfold jointLaw
  rw [eq]
  congr 1
  funext x
  exact Prod.ext (same_projection p r U hu x.val) (same_projection q s U hv x.val)

/-- The inverse theorem. Equal laws of the larger squared projection imply
both equal lists of singular values and equal joint laws of both squared
projections, for arbitrary equal ranks in positive ambient dimension. -/
theorem projection_inverse [NeZero d] {P Q R S : Plane d}
    (hp : finrank ℝ P = k) (hq : finrank ℝ Q = k)
    (hr : finrank ℝ R = k) (hs : finrank ℝ S = k)
    (he : observed P Q = observed R S) :
    cosines k P Q = cosines k R S ∧ jointLaw P Q = jointLaw R S := by
  have hc := recover_cosines hp hq hr hs he
  exact ⟨hc, joint_of_cosines hp hq hr hs hc⟩

end CalendarLaw
