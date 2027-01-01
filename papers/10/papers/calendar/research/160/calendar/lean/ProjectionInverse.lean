module

public import PrincipalBases
public import Inverse
public import Frames
public import PolarLaw
public import RadialWeight

/-!
# Recovery from one spherical maximum

This starts with the original observable and the uniform probability
measure on the sphere. All four subspaces have a common prescribed rank.
There are no conditions on the intersections or the principal angles.
-/
@[expose] public section
noncomputable section
namespace CalendarLaw
open MeasureTheory ProbabilityTheory Module

variable {d k : ℕ}

def peak (P Q : Plane d) (x : Space d) : ℝ :=
  max (‖P.starProjection x‖^2) (‖Q.starProjection x‖^2)

def observed (P Q : Plane d) : Measure ℝ :=
  (uniformSphere d).map (fun x => peak P Q x.val)

theorem peak_homogeneous (P Q : Plane d) (r : ℝ) (_ : 0 < r) (x : Space d) :
    peak P Q (r • x) = r^2 * peak P Q x := by
  simp only [peak, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact (mul_max_of_nonneg _ _ (sq_nonneg r)).symm

theorem peak_law {P Q : Plane d} (hp : finrank ℝ P = k) (hq : finrank ℝ Q = k) :
    (∀ i, cosines k P Q i ∈ Set.Icc (0:ℝ) 1) ∧
    (stdGaussian _).map (peak P Q) = maximumLaw (cosines k P Q) := by
  obtain ⟨p,q,ha,hpq⟩ := between_svd hp hq
  refine ⟨ha, ?_⟩
  have eq : peak P Q =
      readings (fun i => (p i : Space d)) (fun i => (q i : Space d)) := by
    ext x
    rw [peak, readings, projection_energy p, projection_energy q]
  rw [eq]
  exact frame_law ha (ambient_basis p) (ambient_basis q) hpq

/-- Every principal cosine is recovered, in decreasing order and with
its full multiplicity. In particular, repeated zeros and ones are allowed. -/
theorem recover_cosines [NeZero d] {P Q R S : Plane d}
    (hp : finrank ℝ P = k) (hq : finrank ℝ Q = k)
    (hr : finrank ℝ R = k) (hs : finrank ℝ S = k)
    (he : observed P Q = observed R S) :
    cosines k P Q = cosines k R S := by
  have hm (A B : Plane d) : Measurable (peak A B) := by unfold peak; fun_prop
  have gaussian := lift_radial (hm P Q) (hm R S) (peak_homogeneous P Q)
    (peak_homogeneous R S) he (weight d) (weight_measurable d)
  obtain ⟨hc,left⟩ := peak_law hp hq
  obtain ⟨hb,right⟩ := peak_law hr hs
  rw [← radial_weight d, left, right] at gaussian
  have perm := identify hc hb gaussian
  exact List.ofFn_injective (List.Perm.eq_of_pairwise
    (fun _ _ _ _ h h' => le_antisymm h' h)
    (cosine_order P Q) (cosine_order R S) perm)

end CalendarLaw
