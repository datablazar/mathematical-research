import Torus
import Transfer

/-! The vector example itself, including its L¹ normalisation, the scaled
convolution and the maximum of angular tests. No estimates on general
constrained vector fields enter this lower bound. -/
open MeasureTheory NormedSpace Real
open scoped ENNReal
noncomputable section
namespace Concentration
variable {ι : Type*} [Fintype ι] {k : ι → ℤ} {w : ι → ℕ}
  {μ : Measure ℝ} {M Λ : ℕ} {c b : ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H} {W : H → ℝ}

def lineField (M : ℕ) (k : ι → ℤ) (v : H) (x : ι → ℝ) : H :=
  fejer M (phase k x) • v

def smooth (μ : Measure ℝ) (w : ι → ℕ) (j : ℤ) (U : (ι → ℝ) → H) (x : ι → ℝ) : H :=
  ∫ y, U (fun i => x i - ((2:ℝ)^(w i))^j * y i) ∂iid ι μ

def observedMax (μ : Measure ℝ) (w : ι → ℕ) (W : H → ℝ) (b : ℝ)
    (U : (ι → ℝ) → H) (x : ι → ℝ) : ℝ :=
  ⨆ j : ℤ, Transfer.tested W b (smooth μ w j U x)

theorem norm_line [Nonempty ι] [DecidableEq ι] (hk : k ≠ 0) (hm : 0 < M) (hv : ‖v‖ = 1) :
    (∫ x, ‖lineField M k v x‖ ∂iid ι circle) = 1 := by
  simp_rw [lineField,norm_smul,Real.norm_eq_abs,abs_of_nonneg (positive M _),hv,mul_one]
  exact phase_mass hk hm

theorem tested_on_ray (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    Transfer.tested W b (a • v) = W v ^ b * a := by
  rcases ha.eq_or_lt with rfl|h
  · simp [Transfer.tested_zero]
  · rw [Transfer.tested,normalize_smul_of_pos h,normalize_eq_self_of_norm_eq_one hv,
      norm_smul,Real.norm_eq_abs,abs_of_pos h,hv,mul_one,mul_comm]

variable [CompleteSpace H]

theorem smooth_line (M : ℕ) (k : ι → ℤ) (w : ι → ℕ) (μ : Measure ℝ)
    (v : H) (j : ℤ) (x : ι → ℝ) :
    smooth μ w j (lineField M k v) x = average M μ k w j (phase k x) • v := by
  have e (y : ι → ℝ) :
      phase k (fun i => x i - ((2:ℝ)^(w i))^j * y i) =
        phase k x - ∑ i, multiplier k w j i * y i := by
    simp only [phase,multiplier,mul_sub,Finset.sum_sub_distrib,mul_assoc]
  simp_rw [smooth,lineField,e,integral_smul_const,average]

variable [IsProbabilityMeasure μ]

theorem observed_line (hv : ‖v‖ = 1) (hW : 0 < W v) (M : ℕ)
    (k : ι → ℤ) (w : ι → ℕ) (b : ℝ) (x : ι → ℝ) :
    observedMax μ w W b (lineField M k v) x = W v ^ b * maximal M μ k w (phase k x) := by
  rw [observedMax,maximal,Real.mul_iSup_of_nonneg (Real.rpow_nonneg hW.le _)]
  apply iSup_congr
  intro j
  rw [smooth_line,tested_on_ray hv (average_bounds M μ k w j _).1]

variable [Nonempty ι] [DecidableEq ι]

theorem weighted_mass (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ Λ)
    (hm : 4 ≤ M) (hv : ‖v‖ = 1) (hW : 0 < W v) (b : ℝ) (hc : 0 < c)
    (law : LocalMass μ c) :
    (∫ x, ‖lineField M k v x‖ ∂iid ι circle) = 1 ∧
    0 < boxProbability μ (Fintype.card ι) ∧
    W v ^ b * (boxProbability μ (Fintype.card ι) * c / (2:ℝ)^Λ * log ((M:ℝ)/4) / (2*π)) ≤
      ∫ x, observedMax μ w W b (lineField M k v) x ∂iid ι circle := by
  refine ⟨norm_line hk (by omega) hv,box_pos Fintype.card_pos hc law,?_⟩
  simp_rw [observed_line hv hW]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (torus_log hk hw hl hm hc law) (Real.rpow_nonneg hW.le _)
/-- A probability law with density bounded from below on the specified
interval suffices. The estimate in fact holds for every real exponent. -/
theorem weighted_log (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ Λ)
    (hm : 4 ≤ M) (hv : ‖v‖ = 1) (hW : 0 < W v) (b : ℝ) (hc : 0 < c)
    {ρ : ℝ → ℝ≥0∞} (hμ : μ = volume.withDensity ρ)
    (hρ : ∀ᵐ z ∂volume.restrict (Set.Icc (-3:ℝ) 3), ENNReal.ofReal c ≤ ρ z) :
    (∫ x, ‖lineField M k v x‖ ∂iid ι circle) = 1 ∧
    0 < boxProbability μ (Fintype.card ι) ∧
    W v ^ b * (boxProbability μ (Fintype.card ι) * c / (2:ℝ)^Λ * log ((M:ℝ)/4) / (2*π)) ≤
      ∫ x, observedMax μ w W b (lineField M k v) x ∂iid ι circle := by
  exact weighted_mass hk hw hl hm hv hW b hc (localMass_of_density hc.le hμ hρ)

end Concentration
#print axioms Concentration.norm_line
#print axioms Concentration.smooth_line
#print axioms Concentration.observed_line
#print axioms Concentration.weighted_log
