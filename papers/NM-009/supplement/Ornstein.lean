import Actual
import ComplexRows

/-! The scalar comparison on all of Euclidean space, with no parity
assumption. A derivative is an ordered list of coordinate derivatives.
Its multiplicities are its ordinary multi-index. The conclusion is equality
of the coefficient rows on the entire finite-dimensional coordinate space,
including the requested bound on every scalar coefficient. -/
open MeasureTheory Reduction Reduction.Jets
open scoped ContDiff
noncomputable section
namespace Ornstein
variable {ι I J : Type*} [Fintype ι] [Fintype I] {d : ℕ}

theorem from_components {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (A : E →ₗ[𝕜] (I → 𝕜)) (b : E →ₗ[𝕜] 𝕜) (C : ℝ) (e : (ι → ℝ) ≃ₗ[ℝ] E) (hC : 0 ≤ C)
    (l : ι → List (Fin (d+1))) (row : ι → J) (lam : Fin (d+1) → ℝ) (hlam : ∀ k, 0 < lam k)
    (pos : ∀ i, 0 < ∑ k, lam k * (multi (l i) k:ℝ))
    (levels : ∀ i j, row i = row j →
      (∑ k, lam k * (multi (l i) k:ℝ)) = ∑ k, lam k * (multi (l j) k:ℝ))
    (distinct : Function.Injective (fun i => (row i,multi (l i)))) :
    (∀ u : J → (Fin (d+1) → ℝ) → ℝ, (∀ r, ContDiff ℝ ∞ (u r) ∧ HasCompactSupport (u r)) →
      (∫ x, ‖b (e (array l row u x))‖) ≤ C * ∑ j, ∫ x, ‖A (e (array l row u x)) j‖) ↔
      ∃ c : I → 𝕜, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j := by
  classical
  exact Comparison.on_space A b C e hC
    (Comparison.from_jets A b C e hC (jets l row lam hlam pos levels distinct))

def realArray (l : ι → List (Fin (d+1))) (f : (Fin (d+1) → ℝ) → ℝ) (x : Fin (d+1) → ℝ)
    (i : ι) : ℝ := jet (l i) f x

variable (l : ι → List (Fin (d+1))) (lam : Fin (d+1) → ℝ) (D C : ℝ)

/-- Theorem 1.1, real scalars. -/
theorem real (A : (ι → ℝ) →ₗ[ℝ] (I → ℝ)) (b : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hlam : ∀ k, 0 < lam k) (hD : 0 < D) (hC : 0 ≤ C)
    (degree : ∀ i, (∑ k, lam k * (multi (l i) k:ℝ)) = D)
    (distinct : Function.Injective (fun i => multi (l i))) :
    (∀ f : (Fin (d+1) → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, ‖b (realArray l f x)‖) ≤ C * ∑ j, ∫ x, ‖A (realArray l f x) j‖) ↔
      ∃ c : I → ℝ, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j := by
  have h := from_components A b C (LinearEquiv.refl ℝ _) hC l (fun _ => ()) lam hlam
    (fun i => by rw [degree]; exact hD)
    (fun i j _ => (degree i).trans (degree j).symm)
    (fun _ _ eq => distinct (congrArg Prod.snd eq))
  constructor
  · intro tests
    apply h.mp
    intro u hu
    exact tests (u ()) (hu ()).1 (hu ()).2
  intro coeff f hf hc
  exact h.mpr coeff (fun _ => f) (fun _ => ⟨hf,hc⟩)

/-- Theorem 1.1, complex scalars with complex-valued test functions. -/
theorem complex (A : (ι → ℂ) →ₗ[ℂ] (I → ℂ)) (b : (ι → ℂ) →ₗ[ℂ] ℂ)
    (hlam : ∀ k, 0 < lam k) (hD : 0 < D) (hC : 0 ≤ C)
    (degree : ∀ i, (∑ k, lam k * (multi (l i) k:ℝ)) = D)
    (distinct : Function.Injective (fun i => multi (l i))) :
    (∀ f : (Fin (d+1) → ℝ) → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, ‖b (complexArray l f x)‖) ≤ C * ∑ j, ∫ x, ‖A (complexArray l f x) j‖) ↔
      ∃ c : I → ℂ, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j := by
  rw [← complex_rows_iff l A b C]
  apply from_components A b C (complexRows ι) hC _ _ lam hlam
  · intro i
    rw [degree]
    exact hD
  · intro i j _
    exact (degree i.1).trans (degree j.1).symm
  intro i j h
  exact Prod.ext (distinct (congrArg Prod.snd h)) (congrArg Prod.fst h)

end Ornstein

#print axioms Ornstein.real
#print axioms Ornstein.complex
