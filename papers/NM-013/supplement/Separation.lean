import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Scalar part of the separation argument. The calculus estimates for the
power difference g and the initial reduction from a tube collision are external. -/
open Finset
noncomputable section
namespace Planar

/-- Complex roots may be replaced by two real arms, with no loss. -/
theorem modulus_arms {ι : Type*} (s : Finset ι) (z : ι → ℂ) (y a : ℝ)
    (ha : 0 ≤ a) (sep : ∀ i ∈ s, 1 ≤ |(|y| - ‖z i‖*a)|) :
    1 ≤ ‖∏ i ∈ s, ((y:ℂ) - z i * (a:ℂ))‖ := by
  rw [norm_prod]
  refine one_le_prod₀ fun i hi => (sep i hi).trans ?_
  have h := abs_norm_sub_norm_le (y:ℂ) (z i * (a:ℂ))
  rwa [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg ha] at h

/-- No lower bound on q−1 is used. -/
theorem collision_ratio (g : ℝ → ℝ) (x m q t : ℝ) (hx : 0 < x) (hm : 0 < m)
    (ht1 : t ≤ 1)
    (growth : m*x ≤ g x - 1) (err : |g x - q| ≤ m*(t/10)*x) :
    1 < q := by
  have v := mul_le_mul_of_nonneg_left ht1 (mul_pos hm hx).le
  linarith [mul_pos hm hx, (abs_le.mp err).2]

private def f (x : ℝ) := Real.log (1 + 1/x)

private theorem one_side (x u t : ℝ) (hx : 0 < x) (hu : 0 < u) (ht : 0 < t)
    (diff : u - x ≤ t*x) : f x - f u ≤ t := by
  have h : (1 + 1/x)/(1 + 1/u) ≤ t+1 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<1+1/u)).mpr
    field_simp
    nlinarith only [diff, mul_pos (mul_pos ht hx) hu]
  unfold f
  rw [← Real.log_div (by positivity) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (1+1/x)/(1+1/u))]

/-- For a collision and g(u)=q, the bin location is stable even if u→0. -/
theorem inverse_stability (g : ℝ → ℝ) (x u m q t : ℝ)
    (hx : 0 < x) (hu : 0 < u) (hm : 0 < m) (ht : 0 < t) (ht1 : t ≤ 1)
    (inverse : g u = q) (slope : m * |x-u| ≤ |g x - g u|)
    (err : |g x - q| ≤ m*(t/10)*x) :
    |Real.log (1+1/x) - Real.log (1+1/u)| ≤ t := by
  rw [inverse] at slope
  have h : |x-u| ≤ t/10*x := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc]
    exact slope.trans err
  have h' := abs_sub_le_iff.mp h
  have hu2 : x ≤ 2*u := by nlinarith [h'.1, mul_le_mul_of_nonneg_right ht1 hx.le]
  apply abs_sub_le_iff.mpr
  exact ⟨one_side x u t hx hu ht (by linarith [h'.2,mul_pos ht hx]),
      one_side u x t hu hx ht (by nlinarith [h'.1, mul_le_mul_of_nonneg_left hu2 ht.le])⟩

theorem separation_lower (u X t : ℝ) (hu : 0 < u) (huX : u ≤ X) (ht : 0 < t)
    (small : 10*t*(1+X) ≤ 1) : 10*t ≤ Real.log (1+1/u) := by
  have v := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+1/u)⁻¹)
  rw [Real.log_inv] at v
  have w : (1+1/u)⁻¹ ≤ 1-10*t := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left huX ht.le]
  linarith

/-- A forbidden integer difference is positive and in an interval of length four. -/
theorem forbidden_bins (a b l t : ℝ) (ht : 0 < t) (hl : 10*t ≤ l)
    (dist : |(a-b) - l| ≤ t) :
    let k := ⌊a/t⌋ - ⌊b/t⌋
    0 < k ∧ |(k:ℝ) - l/t| ≤ 2 := by
  have z : |(a/t-b/t)-l/t| ≤ 1 := by
    rw [← sub_div, ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht, one_mul]
    exact dist
  have h := abs_sub_le_iff.mp z
  have lo : 10 ≤ l/t := (le_div_iff₀ ht).mpr hl
  have v := Int.floor_le (a/t)
  have w := Int.floor_le (b/t)
  have v' := Int.lt_floor_add_one (a/t)
  have w' := Int.lt_floor_add_one (b/t)
  dsimp
  constructor
  · have j : (0:ℝ) < (⌊a/t⌋:ℝ) - (⌊b/t⌋:ℝ) := by linarith [h.2]
    exact_mod_cast j
  · rw [Int.cast_sub]
    apply abs_sub_le_iff.mpr
    constructor <;> linarith [h.1, h.2]
end Planar
