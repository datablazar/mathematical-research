import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Real expansion of a Fejér kernel. The torus period is 2π. -/
open MeasureTheory Real Finset
noncomputable section
namespace Concentration

def fejer (M : ℕ) (x : ℝ) :=
  (∑ i ∈ range M, ∑ j ∈ range M, cos (((i:ℝ)-j)*x)) / (M:ℝ)

theorem squares (M : ℕ) (x : ℝ) :
    fejer M x = ((∑ i ∈ range M, cos (i*x))^2 + (∑ i ∈ range M, sin (i*x))^2) / M := by
  simp only [fejer,sub_mul,cos_sub,Finset.sum_add_distrib,sq]
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem positive (M : ℕ) (x : ℝ) : 0 ≤ fejer M x := by
  rw [squares]
  positivity

theorem continuous (M : ℕ) : Continuous (fejer M) := by
  unfold fejer
  fun_prop

private theorem ortho (i j : ℕ) :
    (∫ x in -π..π, cos (((i:ℝ)-j)*x)) = if j=i then 2*π else 0 := by
  by_cases h : j=i
  · subst j; simp; ring
  have e : (i:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
  have zero : sin (((i:ℝ)-j)*π) = 0 := by
    simpa only [Int.cast_sub,Int.cast_natCast] using sin_int_mul_pi ((i:ℤ)-j)
  rw [ite_eq_right h,intervalIntegral.integral_comp_mul_left cos e,integral_cos,
      mul_neg,sin_neg,zero]
  simp

theorem mass (M : ℕ) (h : 0 < M) : (∫ x in -π..π, fejer M x) = 2*π := by
  unfold fejer
  rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
  · apply (div_eq_iff (Nat.cast_ne_zero.mpr h.ne')).mpr
    calc
      _ = ∑ _i ∈ range M, 2*π := by
        apply sum_congr rfl
        intro i hi
        rw [intervalIntegral.integral_finsetSum]
        · simp [ortho,hi]
        exact fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
      _ = _ := by simp [mul_comm]
  exact fun i _ => Continuous.intervalIntegrable (by fun_prop) _ _

theorem central (M : ℕ) (hm : 0 < M) (x : ℝ) (hx : |x| ≤ 1/(M:ℝ)) :
    (M:ℝ)/2 ≤ fejer M x := by
  have pos : 0 < (M:ℝ) := by exact_mod_cast hm
  have term (i j : ℕ) (hi : i ∈ range M) (hj : j ∈ range M) :
      1/2 ≤ cos (((i:ℝ)-j)*x) := by
    have ui : (i:ℝ)<M := by exact_mod_cast mem_range.mp hi
    have uj : (j:ℝ)<M := by exact_mod_cast mem_range.mp hj
    have b : |(i:ℝ)-j| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
    have u : |((i:ℝ)-j)*x| ≤ 1 := by
      rw [abs_mul]
      apply (mul_le_mul b hx (abs_nonneg _) pos.le).trans_eq
      field_simp
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [abs_nonneg (((i:ℝ)-j)*x),sq_abs (((i:ℝ)-j)*x)]
  unfold fejer
  apply (le_div_iff₀ pos).mpr
  calc
    _ = ∑ _i ∈ range M, ∑ _j ∈ range M, (1/2:ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum fun i hi => sum_le_sum fun j hj => term i j hi hj

end Concentration
#print axioms Concentration.squares
#print axioms Concentration.mass
#print axioms Concentration.central
