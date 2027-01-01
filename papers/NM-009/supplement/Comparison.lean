import Means
import Envelope
import Factor
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic

/-! Assemble the scalar comparison over either field. The real linear
equivalence identifies the array of real coordinates with the coefficient
space, including when the scalar field is complex. The remaining geometric
inputs are the box and wave approximation laws for the test jets. -/
open MeasureTheory Reduction
noncomputable section
namespace Comparison

variable {ι κ I 𝕜 E : Type*} [Fintype ι] [Fintype I]
  [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
variable (A : E →ₗ[𝕜] (I → 𝕜)) (b : E →ₗ[𝕜] 𝕜) (C : ℝ) (e : (ι → ℝ) ≃ₗ[ℝ] E)

def difference (x : ι → ℝ) := C * (∑ j, ‖A (e x) j‖) - ‖b (e x)‖

theorem regular_difference :
    ∃ K : ℝ, 0 ≤ K ∧ Regular (difference A b C e) K := by
  let R : I → (ι → ℝ) →L[ℝ] 𝕜 :=
    fun j => ((LinearMap.proj j).comp ((A.restrictScalars ℝ).comp e.toLinearMap)).toContinuousLinearMap
  let S := ((b.restrictScalars ℝ).comp e.toLinearMap).toContinuousLinearMap
  have E' (x : ι → ℝ) : difference A b C e x = C*(∑ j, ‖R j x‖) - ‖S x‖ := rfl
  refine ⟨|C| *(∑ j, ‖R j‖)+‖S‖, by positivity, ?_, ?_⟩
  · intro x y
    have est (f : (ι → ℝ) →L[ℝ] 𝕜) : |‖f x‖-‖f y‖| ≤ ‖f‖*‖x-y‖ := by
      apply (abs_norm_sub_norm_le (f x) (f y)).trans
      rw [← map_sub]
      exact f.le_opNorm _
    have sm : |(∑ j, ‖R j x‖)-(∑ j, ‖R j y‖)| ≤ (∑ j, ‖R j‖)*‖x-y‖ := by
      rw [← Finset.sum_sub_distrib,Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => est _)
    rw [E',E',sub_sub_sub_comm,← mul_sub,add_mul,mul_assoc]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left sm (abs_nonneg C)) (est S)
  intro s hs x
  simp only [E',map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,← Finset.mul_sum]
  ring

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq J]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Set (Ω → ι → ℝ)}
variable {α : ι → κ → ℕ} {row : ι → J} {φ : ι → ℝ}

/-- The test-family hypotheses do not mention the scalar maps or the envelope. -/
structure JetTests (μ : Measure Ω) (T : Set (Ω → ι → ℝ)) (α : ι → κ → ℕ)
    (row : ι → J) (φ : ι → ℝ) : Prop where
  distinct : Function.Injective (fun i => (row i,α i))
  zero : (0 : Ω → ι → ℝ) ∈ T
  integrable : ∀ u ∈ T, Integrable u μ
  smul : ∀ s : ℝ, 0 ≤ s → ∀ u ∈ T, s • u ∈ T
  boxes : ∀ K : ℝ, 0 ≤ K → ∀ g : T, BoxApproximation μ T K g.val
  waves : ∀ K : ℝ, 0 ≤ K → WaveApproximation μ T K α row φ

theorem from_jets (hC : 0 ≤ C) (jets : JetTests μ T α row φ) :
    (∀ u ∈ T, 0 ≤ ∫ ω, difference A b C e (u ω) ∂μ) ↔
    ∃ c : I → 𝕜, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j := by
  rw [← factor A b C hC]
  constructor
  · intro comp
    obtain ⟨K,hK,hV⟩ := regular_difference A b C e
    have data : EnvelopeData μ T (difference A b C e) K :=
      ⟨jets.zero,jets.integrable,jets.smul,hK,hV,comp⟩
    have avg := circles_of_laws hK (regular_envelope data)
      (fun g => envelope_gluing data g (jets.boxes K hK g)) (jets.waves K hK)
    have even (x : ι → ℝ) : difference A b C e (-x) = difference A b C e x := by
      simp [difference]
    intro x
    have hx := circle_positivity jets.distinct hK (regular_envelope data) avg
      (envelope_minorant data) even (e.symm x)
    simpa only [difference,e.apply_symm_apply,sub_nonneg] using hx
  intro point u _hu
  exact integral_nonneg fun ω => sub_nonneg.mpr (point (e (u ω)))

end Comparison
#print axioms Comparison.regular_difference
#print axioms Comparison.from_jets
