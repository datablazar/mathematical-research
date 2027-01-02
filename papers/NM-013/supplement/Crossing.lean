import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Order of summation in the first-crossing argument. The space X may include the discrete
scale j. For each k we first take the disjoint union of later hit events,
then split into geometric ratio bands. The band bound is an input from the oscillation bound.
No independence or monotonicity of the ratios is assumed. -/

namespace Mixing
open MeasureTheory Finset
open scoped ENNReal

private lemma price :
    (∑' n : ℕ, ENNReal.ofReal ((1/2:ℝ)^n) * ENNReal.ofReal (n+1:ℝ)) = 4 := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖(1/2:ℝ)‖ < 1 by norm_num)
  have h2 := hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
  have h : HasSum (fun n : ℕ => (1/2:ℝ)^n * (n+1:ℝ)) 4 := by
    convert h1.add h2 using 1
    · ext n
      ring
    · norm_num
  simp_rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)^(_ : ℕ))]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq]
  norm_num

theorem crossing_cost {X I J : Type*} [MeasurableSpace X] {μ : Measure X}
    (levels : Finset I) (later : I → Finset J) (hit : I → J → Set X)
    (band : I → ℕ → Set X) (r f : I → X → ℝ≥0∞) (C : ℝ≥0∞)
    (hm : ∀ k ∈ levels, ∀ m ∈ later k, MeasurableSet (hit k m))
    (hd : ∀ k ∈ levels, Set.PairwiseDisjoint (↑(later k)) (hit k))
    (hf : ∀ k ∈ levels, Measurable (f k))
    (cover : ∀ k ∈ levels, (⋃ m ∈ later k, hit k m) ⊆ ⋃ n, band k n)
    (rate : ∀ k ∈ levels, ∀ n, ∀ x ∈ band k n, r k x ≤ ENNReal.ofReal ((1/2:ℝ)^n))
    (estimate : ∀ k ∈ levels, ∀ n, (∫⁻ x in band k n, f k x ∂μ) ≤
      ENNReal.ofReal (n+1:ℝ) * C) :
    (∑ k ∈ levels, ∑ m ∈ later k, ∫⁻ x in hit k m, r k x * f k x ∂μ) ≤
      levels.card * (4*C) := by
  classical
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k hk => ?_
  rw [← lintegral_biUnion_finset (hd k hk) (hm k hk)]
  refine (lintegral_mono_set (cover k hk)).trans ?_
  refine (lintegral_iUnion_le (band k) _).trans ?_
  calc
    _ ≤ ∑' n : ℕ, (ENNReal.ofReal ((1/2:ℝ)^n) * ENNReal.ofReal (n+1:ℝ)) * C := by
      refine tsum_le_tsum fun n => ?_
      calc
        _ ≤ ∫⁻ x in band k n, ENNReal.ofReal ((1/2:ℝ)^n) * f k x ∂μ :=
          setLIntegral_mono ((hf k hk).const_mul _) fun x hx =>
            mul_le_mul' (rate k hk n x hx) le_rfl
        _ ≤ _ := by
          rw [lintegral_const_mul _ (hf k hk), mul_assoc]
          exact mul_le_mul' le_rfl (estimate k hk n)
    _ = 4*C := by rw [ENNReal.tsum_mul_right, price]

end Mixing
