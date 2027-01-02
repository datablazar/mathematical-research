import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! Resampling a coordinate of a finite product of probability laws.
The probability in the remaining coordinates includes the singleton case. -/

open MeasureTheory Set
noncomputable section
namespace Concentration

abbrev iid (ι : Type*) [Fintype ι] (μ : Measure ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => μ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replacing coordinate i by an independent draw leaves the joint law unchanged. -/
theorem resample_preserving (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((iid ι μ).prod μ) (iid ι μ) := by
  have hm : Measurable (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) :=
    measurable_update'
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (univ.pi s) =
      ((Finset.univ.erase i : Finset ι) : Set ι).pi s ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [mem_preimage, mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, ?_⟩
      · simpa only [Function.update_of_ne hj] using h j
      · simpa only [Function.update_self] using h i
    rintro ⟨hx, hy⟩ j
    by_cases h : j = i
    · subst j
      rwa [Function.update_self]
    rw [Function.update_of_ne h]
    exact hx j h
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod,
    Measure.pi_pi_finset]
  exact Finset.prod_erase_mul _ (fun j => μ (s j)) (Finset.mem_univ i)

theorem resample (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι)
    {f : (ι → ℝ) → ℝ} (hf : Integrable f (iid ι μ)) :
    (∫ x, f x ∂iid ι μ) = ∫ x, ∫ y, f (Function.update x i y) ∂μ ∂iid ι μ := by
  let g := fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2
  have h := resample_preserving μ i
  have I : Integrable (f ∘ g) ((iid ι μ).prod μ) :=
    (h.integrable_comp hf.aestronglyMeasurable).mpr hf
  have a : AEStronglyMeasurable f (((iid ι μ).prod μ).map g) :=
    h.map_eq.symm ▸ hf.aestronglyMeasurable
  calc
    _ = ∫ x, f x ∂(((iid ι μ).prod μ).map g) := by rw [show _ = iid ι μ from h.map_eq]
    _ = ∫ z, (f ∘ g) z ∂((iid ι μ).prod μ) := integral_map h.aemeasurable a
    _ = _ := integral_prod _ I

theorem resample_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι)
    {f : (ι → ℝ) → ℝ} (hf : Integrable f (iid ι μ)) :
    Integrable (fun x => ∫ y, f (Function.update x i y) ∂μ) (iid ι μ) :=
  ((resample_preserving μ i).integrable_comp hf.aestronglyMeasurable |>.mpr hf).integral_prod_left

theorem box_mass (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι) (b : ℝ) :
    (iid ι μ).real {x | ∀ j, j ≠ i → |x j| ≤ b} =
      μ.real (Set.Icc (-b) b) ^ (Fintype.card ι - 1) := by
  have e : {x : ι → ℝ | ∀ j, j ≠ i → |x j| ≤ b} =
      ((Finset.univ.erase i : Finset ι) : Set ι).pi (fun _ => Icc (-b) b) := by
    ext x
    simp [Set.mem_pi, abs_le]
  rw [e, measureReal_def, measureReal_def, Measure.pi_pi_finset, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ENNReal.toReal_pow]

end Concentration

#print axioms Concentration.resample_preserving
#print axioms Concentration.resample
#print axioms Concentration.resample_integrable
#print axioms Concentration.box_mass
