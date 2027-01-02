import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The local logarithmic improvement. Normalize the restriction to the box to
a probability measure and divide the maximal function by C m / |Q|.
The square tail bound is K ≤ 2^n. The cap is arbitrary. -/
open Finset MeasureTheory
noncomputable section
namespace Planar
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private def band (H : Ω → ℝ) (k : ℕ) :=
  {x | (2 : ℝ)^k < H x}.indicator (fun _ => (2 : ℝ)^k)

omit [MeasurableSpace Ω] in
private lemma band_cover (H : Ω → ℝ) (x : Ω) (p : ℕ) :
    min (H x) (2^p) ≤ 1 + ∑ k ∈ range p, band H k x := by
  induction p with
  | zero => simp
  | succ p hp =>
    rw [sum_range_succ, pow_succ]
    by_cases h : 2^p < H x
    · have t : band H p x = 2^p := Set.indicator_of_mem h _
      rw [t]
      rw [min_eq_right h.le] at hp
      linarith only [hp, min_le_right (H x) (2^p*2)]
    · have t : band H p x = 0 := Set.indicator_of_notMem h _
      rw [t, add_zero]
      rw [min_eq_left (le_of_not_gt h)] at hp
      exact (min_le_left _ _).trans hp

/-- A bounded local maximum, with two weak estimates, costs logarithmically
in the factor in the second estimate. No dependence on the cap remains. -/
theorem weak_layers (H : Ω → ℝ) (n : ℕ) (B : ℝ)
    (meas : Measurable H) (integ : Integrable H μ) (cap : ∀ x, H x ≤ B)
    (weak : ∀ k : ℕ, 2^k * μ.real {x | (2:ℝ)^k < H x} ≤ 1)
    (square : ∀ k : ℕ, (2^k)^2 * μ.real {x | (2:ℝ)^k < H x} ≤ 2^n) :
    (∫ x, H x ∂μ) ≤ (n : ℝ) + 3 := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt B (by norm_num : (1:ℝ)<2)
  have hB : B ≤ (2:ℝ)^(n+p) := hp.le.trans (by
    rw [pow_add]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  have ms (k : ℕ) : MeasurableSet {x | (2:ℝ)^k < H x} :=
    measurableSet_lt measurable_const meas
  have ib (k : ℕ) : Integrable (band H k) μ := (integrable_const _).indicator (ms k)
  have value (k : ℕ) : (∫ x, band H k x ∂μ) = 2^k * μ.real {x | (2:ℝ)^k < H x} := by
    unfold band
    rw [integral_indicator_const _ (ms k), smul_eq_mul, mul_comm]
  have low : (∑ k ∈ range n, ∫ x, band H k x ∂μ) ≤ n := by
    calc
      _ ≤ ∑ _k ∈ range n, (1:ℝ) := sum_le_sum fun i _ => (value i).le.trans (weak i)
      _ = n := by simp
  have high : (∑ k ∈ range p, ∫ x, band H (n+k) x ∂μ) ≤ 2 := by
    refine le_trans (sum_le_sum fun k _ => ?_) (sum_geometric_two_le p)
    rw [value, one_div, inv_pow]
    apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(n+k) by positivity)
    calc
      _ = ((2:ℝ)^(n+k))^2 * μ.real {x | (2:ℝ)^(n+k) < H x} := by ring
      _ ≤ 2^n := square _
      _ = _ := by rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have isum := integrable_finsetSum (μ := μ) (f := band H) (range (n+p)) (fun k _ => ib k)
  calc
    _ ≤ ∫ x, 1 + ∑ k ∈ range (n+p), band H k x ∂μ := by
      refine integral_mono integ ((integrable_const _).add isum) fun x => ?_
      exact (min_eq_left ((cap x).trans hB)).symm.le.trans (band_cover H x _)
    _ ≤ _ := by
      rw [integral_add (integrable_const _) isum, integral_finsetSum _ (fun k _ => ib k),
        sum_range_add, integral_const, probReal_univ, one_smul]
      linarith only [low,high]

/-- The frozen inverse-log weight absorbs the full near-direction cost. -/
theorem near_cost (r t : ℝ) (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) (htr : t ≤ 2*r) :
    (1 - Real.log r) / (1 - Real.log t) ≤ 2 := by
  have u := Real.log_nonpos ht.le ht1
  have v := Real.log_le_log ht htr
  rw [Real.log_mul (by norm_num) hr.ne'] at v
  apply (div_le_iff₀ (by linarith : 0 < 1 - Real.log t)).mpr
  linarith only [v,u,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- Compare any positive power with the inverse-log test, including b < 1. -/
theorem power_cost (r b : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hb : 0 < b) :
    r^b * (1 - Real.log r) ≤ 1 + 1/b := by
  let z := -(Real.log r * b)
  have hz : 0 ≤ z := neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hr.le hr1) hb.le)
  have ex := Real.add_one_le_exp z
  have es := Real.one_le_exp_iff.mpr hz
  rw [Real.rpow_def_of_pos hr, show Real.log r * b = -z by simp [z], Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos z)]
  apply le_of_mul_le_mul_right _ hb
  field_simp
  unfold z at ex es
  nlinarith only [ex, es, mul_le_mul_of_nonneg_right es hb.le]

end Planar
