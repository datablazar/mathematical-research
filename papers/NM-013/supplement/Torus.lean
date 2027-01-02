import Profile
import Haar

/-! Normalised torus integrals for the line test. The same nonzero integer
frequency and arbitrary positive integral weights occur at every scale. -/
open MeasureTheory Real Filter
noncomputable section
namespace Concentration
variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
  {k : ι → ℤ} {w : ι → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {M Λ : ℕ} {c : ℝ}

theorem phase_mass (hk : k ≠ 0) (hm : 0 < M) :
    (∫ x, fejer M (phase k x) ∂iid ι circle) = 1 := by
  rw [phase_law hk (Concentration.continuous M).measurable (fejer_periodic M) (fejer_bound M),
    mass M hm, div_self (by positivity)]

theorem torus_log (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ Λ)
    (hm : 4 ≤ M) (hc : 0 < c) (law : LocalMass μ c) :
    (boxProbability μ (Fintype.card ι) * c / (2:ℝ)^Λ) * log ((M:ℝ)/4) / (2*π) ≤
      ∫ x, maximal M μ k w (phase k x) ∂iid ι circle := by
  let f := maximal M μ k w
  let A := boxProbability μ (Fintype.card ι) * c / (2:ℝ)^Λ
  have m : 4 ≤ (M:ℝ) := by exact_mod_cast hm
  have p : 0 < (M:ℝ) := by linarith
  have lo : 0 < 1/(M:ℝ) := by positivity
  have le : 1/(M:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) m
  have ap := box_pos (d := Fintype.card ι) Fintype.card_pos hc law
  have pa : 0 < A := by unfold A; positivity
  have int (a b : ℝ) : IntervalIntegrable f volume a b := maximal_integrable a b
  have h := arc_growth _ _ lo le (fun t => f t / A) ((int _ _).div_const A) (by
    intro t ht
    apply (le_div_iff₀ pa).mpr
    rw [show t⁻¹ * A = A/t by ring]
    exact maximal_profile hk hw hl (by omega) hc law ht.1)
  rw [intervalIntegral.integral_div,show (1:ℝ)/4 / (1/(M:ℝ)) = M/4 by field_simp] at h
  have main : A * log ((M:ℝ)/4) ≤ ∫ t in 1/(M:ℝ)..1/4, f t := by
    rw [mul_comm]
    exact (le_div_iff₀ pa).mp h
  rw [phase_law hk (maximal_measurable M μ k w) (maximal_periodic M μ k w)
    (B := (M:ℝ)) (fun t => by
      rw [abs_of_nonneg (maximal_bounds M μ k w t).1]
      exact (maximal_bounds M μ k w t).2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact main.trans (intervalIntegral.integral_mono_interval
    (by linarith [Real.pi_gt_three]) le (by linarith [Real.pi_gt_three])
    (Eventually.of_forall (fun t => (maximal_bounds M μ k w t).1)) (int _ _))

end Concentration
#print axioms Concentration.phase_mass
#print axioms Concentration.torus_log
