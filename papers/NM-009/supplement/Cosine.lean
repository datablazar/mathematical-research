import Waves
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

/-! The only one-dimensional input needed is the symmetric cosine average.
If a chord fails, a strictly concave quadratic touching from above gives a
negative average. This avoids any approximation of square waves. -/
open Set MeasureTheory Real
noncomputable section
namespace Reduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Regular.continuous {f : E → ℝ} {K : ℝ} (hf : Regular f K) (hK : 0 ≤ K) :
    Continuous f := by
  apply LipschitzWith.continuous (K:=⟨K,hK⟩)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,Real.norm_eq_abs,dist_eq_norm]; exact hf.lip x y

theorem cosine_line {f : E → ℝ} {e : E} (hf : Continuous f)
    (ha : ∀ x : E, ∀ t : ℝ,
       0 ≤ ∫ θ in (0:ℝ)..2*π, gap f x ((t*cos θ) • e)) : Line f e := by
  intro x t
  by_contra! bad
  let g (s : ℝ) := f (x+(t*s) • e)
  have ht : g 1 + g (-1) - 2*g 0 < 0 := by
    simpa [g, gap, sub_eq_add_neg] using bad
  let q := (2*g 0-g 1-g (-1))/4
  let l := (g 1-g (-1))/2
  let H (s : ℝ) := g s - l*s + q*s^2
  have hq : 0 < q := by unfold q; linarith only [ht]
  have c : Continuous H := by unfold H g; fun_prop
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1:ℝ) ≤ 1)) c.continuousOn
  have h0 : H 0 ≤ H y := hmax (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by constructor <;> norm_num)
  have L : -1 < y := lt_of_le_of_ne hy.1 (by
    intro eq; rw [← eq] at h0; unfold H q l at h0; linarith only [h0,ht])
  have R : y < 1 := lt_of_le_of_ne hy.2 (by
    intro eq; rw [eq] at h0; unfold H q l at h0; linarith only [h0,ht])
  let a := min (1-y) (y+1)
  have ap : 0 < a := lt_min (by linarith only [R]) (by linarith only [L])
  let z := x+(t*y) • e
  let D (θ : ℝ) := gap f z ((t*a*cos θ) • e)
  have le (θ : ℝ) : D θ ≤ -2*q*(a*cos θ)^2 := by
    let r := a*cos θ
    have hr : -a ≤ r ∧ r ≤ a := by
      have b := (abs_cos_le_one θ)
      have b' := mul_le_mul_of_nonneg_left b ap.le
      rw [← abs_of_pos ap, ← abs_mul, mul_one,abs_of_pos ap] at b'
      exact abs_le.mp b'
    have aa : a ≤ 1-y := min_le_left _ _
    have ab : a ≤ y+1 := min_le_right _ _
    have hp : H (y+r) ≤ H y := hmax (show y+r ∈ Icc (-1:ℝ) 1 by constructor <;> linarith only [hr.1,hr.2,aa,ab])
    have hm : H (y-r) ≤ H y := hmax (show y-r ∈ Icc (-1:ℝ) 1 by constructor <;> linarith only [hr.1,hr.2,aa,ab])
    have eq : D θ = g (y+r)+g (y-r)-2*g y := by
      simp only [D,gap,z,r,g]
      rw [show x+(t*y) • e+(t*a*cos θ) • e=x+(t*(y+a*cos θ)) • e by module,
          show x+(t*y) • e-(t*a*cos θ) • e=x+(t*(y-a*cos θ)) • e by module]
    rw [eq]
    unfold H at hp hm
    change _ ≤ -2*q*r^2
    linarith only [hp,hm]
  have neg : D 0 < 0 := by
    apply lt_of_le_of_lt (le 0)
    rw [cos_zero, mul_one]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hq) (pow_pos ap _)
  have pos : 0 < 2*π := by positivity
  have lt : (∫ θ in (0:ℝ)..2*π, D θ) < ∫ _ in (0:ℝ)..2*π, (0:ℝ) := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt pos
    · exact (show Continuous D by unfold D gap; fun_prop).continuousOn
    · exact continuousOn_const
    · intro θ _h
      exact (le θ).trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hq.le) (sq_nonneg _))
    exact ⟨0,⟨le_rfl,pos.le⟩,neg⟩
  rw [intervalIntegral.integral_zero] at lt
  exact lt.not_ge (ha z (t*a))

end Reduction
#print axioms Reduction.cosine_line
