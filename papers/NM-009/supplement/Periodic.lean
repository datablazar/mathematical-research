import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform averaging on one interval of the inner cube. Splitting one
period into the remainder and its complement gives the error π M / |L|.
The frequency may have either sign, and the phase may vary arbitrarily. -/
open MeasureTheory Real Filter Topology
noncomputable section
namespace Reduction

variable {F : ℝ → ℝ} {M T : ℝ}

private theorem short_integral (bd : ∀ x, |F x| ≤ M) {x y : ℝ} (le : x ≤ y) :
    |∫ s in x..y, F s| ≤ M*(y-x) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=x) (b:=y) (f:=F)
    (C:=M) (fun s _ => by rw [Real.norm_eq_abs]; exact bd s)
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr le)] at h

theorem period_remainder (cont : Continuous F) (per : Function.Periodic F T)
    (pos : 0 < T) (bd : ∀ x, |F x| ≤ M) (u v : ℝ) :
    |(∫ x in u..v, F x) - (v-u)/T * ∫ x in (0:ℝ)..T, F x| ≤ T*M/2 := by
  let n := ⌊(v-u)/T⌋
  let r := Int.fract ((v-u)/T) * T
  have rem : r + n • T = v-u := Int.fract_div_mul_self_add_zsmul_eq T (v-u) pos.ne'
  have hr : 0 ≤ r ∧ r < T := Int.fract_div_mul_self_mem_Ico T (v-u) pos
  let A := ∫ x in u..u+r, F x
  let B := ∫ x in u+r..u+T, F x
  let I := ∫ x in (0:ℝ)..T, F x
  have whole : (∫ x in u..u+T, F x) = I := by
    rw [per.intervalIntegral_add_eq u 0,zero_add]
  have split : I = A+B := by
    rw [← whole]
    exact (intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable u (u+r))
      (cont.intervalIntegrable _ _)).symm
  have complete : (∫ x in u..v, F x) = A + n*I := by
    rw [show v = u+r+n • T by linarith only [rem],
        ← intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable u (u+r))
          (cont.intervalIntegrable _ _),
        per.intervalIntegral_add_zsmul_eq n (u+r) (fun s t => cont.intervalIntegrable s t),
        per.intervalIntegral_add_eq (u+r) 0,zero_add,zsmul_eq_mul]
  have piece : (∫ x in u..v, F x) - (v-u)/T*I = (1-r/T)*A-r/T*B := by
    rw [complete,← rem,zsmul_eq_mul,split]
    field_simp
    ring
  have ma : |A| ≤ M*r := by
    simpa [A] using short_integral bd (show u ≤ u+r by linarith only [hr.1])
  have mb : |B| ≤ M*(T-r) := by
    simpa [B] using short_integral bd (show u+r ≤ u+T by linarith only [hr.2])
  have left : 0 ≤ 1-r/T := sub_nonneg.mpr ((div_le_one pos).mpr hr.2.le)
  have right := div_nonneg hr.1 pos.le
  have nm := (abs_nonneg _).trans (bd 0)
  change |(∫ x in u..v, F x) - (v-u)/T*I| ≤ _
  rw [piece]
  calc
    _ ≤ |(1-r/T)*A| + |r/T*B| := abs_sub _ _
    _ ≤ (1-r/T)*(M*r) + r/T*(M*(T-r)) := by
      rw [abs_mul,abs_mul,abs_of_nonneg left,abs_of_nonneg right]
      exact add_le_add (mul_le_mul_of_nonneg_left ma left) (mul_le_mul_of_nonneg_left mb right)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg nm (sq_nonneg (T-2*r))]

theorem periodic_error (cont : Continuous F) (per : Function.Periodic F (2*π))
    (bd : ∀ x, |F x| ≤ M) (a b δ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    |(∫ x in a..b, F (L*x+δ)) - (b-a)/(2*π) * ∫ x in (0:ℝ)..2*π, F x| ≤ π*M/|L| := by
  have pos : 0 < 2*π := by positivity
  let I := ∫ x in (0:ℝ)..2*π, F x
  have aux := period_remainder cont per pos bd (L*a+δ) (L*b+δ)
  have he : (∫ x in a..b, F (L*x+δ)) - (b-a)/(2*π)*I =
      L⁻¹ * ((∫ x in L*a+δ..L*b+δ, F x) - ((L*b+δ)-(L*a+δ))/(2*π)*I) := by
    rw [intervalIntegral.integral_comp_mul_add F hL,smul_eq_mul]
    field_simp
    ring
  change |(∫ x in a..b, F (L*x+δ)) - (b-a)/(2*π)*I| ≤ _
  rw [he,abs_mul,abs_inv]
  apply (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ |L|⁻¹)).trans_eq
  ring

theorem periodic_limit (cont : Continuous F) (per : Function.Periodic F (2*π))
    (bd : ∀ x, |F x| ≤ M) (a b : ℝ) {α : Type*} {l : Filter α} (L δ : α → ℝ)
    (freq : Tendsto (fun i => |L i|) l atTop) :
    Tendsto (fun i => ∫ x in a..b, F (L i*x+δ i)) l
      (𝓝 ((b-a)/(2*π) * ∫ x in (0:ℝ)..2*π, F x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop freq (a:=π*M)) (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [freq.eventually (eventually_gt_atTop 0)] with i hi
  rw [Real.norm_eq_abs]
  exact periodic_error cont per bd a b (δ i) (abs_pos.mp hi)

end Reduction
#print axioms Reduction.period_remainder
#print axioms Reduction.periodic_error
#print axioms Reduction.periodic_limit
