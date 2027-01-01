import FourPoint
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Tactic.FunProp

/-! Identify the two real coordinate planes with the two copies of ℂ.
The definition below uses the circle submean characterization on the whole plane. -/
open Complex Real
namespace Separate

def Submean (f : ℂ → ℝ) : Prop :=
  Continuous f ∧ ∀ z : ℂ, ∀ r : ℝ, 0 < r → f z ≤ circleAverage f z r

private theorem turn (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun h => f (I*h)) 0 r = circleAverage f 0 r := by
  have shift (t : ℝ) : circleMap 0 r (t + π/2) = I * circleMap 0 r t := by
    simpa [circleMap_pi_div_two, mul_comm I] using
      (circleMap_zero_mul r 1 t (π/2)).symm
  rw [circleAverage_eq_integral_add (f:=f) (c:=0) (R:=r) (π/2), circleAverage_def]
  simp only [shift]

private theorem half (f : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun h => f (-h)) 0 r = circleAverage f 0 r := by
  have u := (turn (fun h => f (I*h)) r).trans (turn f r)
  simpa only [← mul_assoc,I_mul_I,neg_one_mul] using u

theorem means (w : ℂ) : Submean (fun z => witness z w) := by
  have cont : Continuous (fun z => witness z w) := by unfold witness size; fun_prop
  refine ⟨cont,?_⟩
  intro z r _hr
  let f := fun h => witness (h+z) w
  have cf : Continuous f := cont.comp (continuous_id.add continuous_const)
  have cm : Continuous (fun h => f (-h)) := cf.comp continuous_neg
  have ci : Continuous (fun h => f (I*h)) := cf.comp (continuous_const.mul continuous_id)
  have cn : Continuous (fun h => f (-(I*h))) := cm.comp (continuous_const.mul continuous_id)
  let g := fun h => f h + f (-h) + f (I*h) + f (-(I*h))
  have cg : Continuous g := ((cf.add cm).add ci).add cn
  have eq : circleAverage g 0 r = 4*circleAverage f 0 r := by
    change circleAverage (f + (fun h => f (-h)) + (fun h => f (I*h)) +
      (fun h => f (-(I*h)))) 0 r = _
    rw [circleAverage_add ((cf.add cm).add ci).continuousOn.circleIntegrable'
          cn.continuousOn.circleIntegrable',
        circleAverage_add (cf.add cm).continuousOn.circleIntegrable'
          ci.continuousOn.circleIntegrable',
        circleAverage_add cf.continuousOn.circleIntegrable' cm.continuousOn.circleIntegrable',
        turn (fun h => f (-h)),turn f,half f]
    ring
  have ge : 4*witness z w ≤ circleAverage g 0 r := by
    rw [← circleAverage_const (4*witness z w) 0 r]
    apply circleAverage_mono (circleIntegrable_const _ _ _) cg.continuousOn.circleIntegrable'
    intro h _hh
    simpa only [g,f,add_comm _ z,sub_eq_add_neg] using four z w h
  have e : circleAverage f 0 r = circleAverage (fun z => witness z w) z r :=
    circleAverage_map_add_const (f:=fun z => witness z w) (c:=z) (R:=r)
  rw [eq,e] at ge
  linarith only [ge]

theorem symmetry (z w : ℂ) : witness z w = witness w z := by
  unfold witness size; rw [norm_sub_rev,add_comm (‖z‖^2)]

theorem homogeneous (z w : ℂ) (t : ℝ) :
    witness (t • z) (t • w) = |t| * witness z w := by
  have hs : size (t • z) (t • w) = |t| * size z w := by
    apply (sq_eq_sq₀ (show 0 ≤ size (t • z) (t • w) from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (show 0 ≤ size z w from Real.sqrt_nonneg _))).mp
    rw [size_sq, mul_pow, size_sq,norm_smul,norm_smul,Real.norm_eq_abs]
    ring
  unfold witness
  rw [hs,← smul_sub, norm_smul,Real.norm_eq_abs]
  ring

private theorem size_diff (z w u v : ℂ) :
    size z w - size u v ≤ ‖z-u‖+‖w-v‖ := by
  have p := size_ge z w
  have q := size_ge u v
  have h : 0 ≤ size z w + size u v :=
    add_nonneg ((norm_nonneg _).trans p.1) ((norm_nonneg _).trans q.1)
  rcases h.eq_or_lt with h0|h0
  · linarith [norm_nonneg z,norm_nonneg u,norm_nonneg (z-u),norm_nonneg (w-v)]
  apply le_of_mul_le_mul_right _ h0
  have a := mul_le_mul (norm_sub_norm_le z u) (add_le_add p.1 q.1)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have b := mul_le_mul (norm_sub_norm_le w v) (add_le_add p.2 q.2)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  linarith only [a,b,size_sq z w,size_sq u v]

theorem lip (z w u v : ℂ) :
    |witness z w - witness u v| ≤ (9/8:ℝ)*(‖z-u‖+‖w-v‖) := by
  have a := size_diff z w u v
  have b := size_diff u v z w
  rw [norm_sub_rev u z,norm_sub_rev v w] at b
  have c := abs_norm_sub_norm_le (z-w) (u-v)
  rw [show z-w-(u-v)=z-u-(w-v) by ring] at c
  have d := abs_le.mp (c.trans (norm_sub_le _ _))
  unfold witness
  rw [abs_le]
  constructor <;> linarith only [a,b,d.1,d.2]

theorem counterexample : ∃ F : ℂ → ℂ → ℝ,
    (∀ z w u v, |F z w - F u v| ≤ (9/8:ℝ)*(‖z-u‖+‖w-v‖)) ∧
    (∀ z w (t : ℝ), F (t • z) (t • w) = |t| * F z w) ∧
    (∀ w, Submean (fun z => F z w)) ∧
    (∀ z, Submean (fun w => F z w)) ∧ F 1 1 < 0 := by
  refine ⟨witness,lip,homogeneous,means,?_,?_⟩
  · intro z
    rw [show (fun w => witness z w)=(fun w => witness w z) from funext (symmetry z)]
    exact means z
  · simp only [witness,size,sub_self,norm_zero,norm_one,zero_sub,Left.neg_neg_iff]
    positivity

end Separate
#print axioms Separate.means
#print axioms Separate.counterexample
