import Jets
import Law
import Comparison

/-! Pass from a comparison on the open cube to the usual whole-space
L¹ inequality. The forward implication uses only tests supported inside
the cube. In the reverse implication the coefficient identity gives
pointwise domination on the entire space, without rescaling any test. -/
open MeasureTheory Reduction Reduction.Jets Set
open scoped ContDiff
noncomputable section
namespace Comparison

variable {ι I J 𝕜 E : Type*} [Fintype ι] [Fintype I]
  [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
variable {d : ℕ}

/-- Only the finitely many components occurring in the array matter.
They need not have a common prescribed compact support. -/
theorem array_compact (l : ι → List (Fin d)) (row : ι → J)
    {u : J → (Fin d → ℝ) → ℝ} (hu : ∀ r, HasCompactSupport (u r)) :
    HasCompactSupport (array l row u) := by
  have compact : IsCompact (⋃ i, tsupport (u (row i))) := isCompact_iUnion fun i => hu (row i)
  apply HasCompactSupport.intro compact
  intro x hx
  ext i
  exact image_eq_zero_of_notMem_tsupport (f := jet (l i) (u (row i)))
    (fun h => hx (mem_iUnion.mpr ⟨i,tsupport_jet (l i) _ h⟩))

variable (A : E →ₗ[𝕜] (I → 𝕜)) (b : E →ₗ[𝕜] 𝕜) (C : ℝ) (e : (ι → ℝ) ≃ₗ[ℝ] E)

/-- Each scalar output norm is integrable by continuity and compact support.
Thus the sign of the integrated difference is the comparison of L¹ norms. -/
theorem integral_difference {l : ι → List (Fin d)} {row : ι → J}
    {u : J → (Fin d → ℝ) → ℝ}
    (hu : ∀ r, ContDiff ℝ ∞ (u r) ∧ HasCompactSupport (u r)) :
    (0 ≤ ∫ x, difference A b C e (array l row u x)) ↔
      (∫ x, ‖b (e (array l row u x))‖) ≤ C * ∑ j, ∫ x, ‖A (e (array l row u x)) j‖ := by
  let R : I → (ι → ℝ) →L[ℝ] 𝕜 :=
    fun j => ((LinearMap.proj j).comp ((A.restrictScalars ℝ).comp e.toLinearMap)).toContinuousLinearMap
  let S := ((b.restrictScalars ℝ).comp e.toLinearMap).toContinuousLinearMap
  let v := array l row u
  have cv : Continuous v := array_cont l row (fun r => (hu r).1)
  have pv : HasCompactSupport v := array_compact l row (fun r => (hu r).2)
  have int (f : (ι → ℝ) →L[ℝ] 𝕜) : Integrable (fun x => ‖f (v x)‖) :=
    ((f.continuous.comp cv).integrable_of_hasCompactSupport
      (pv.comp_left (g := f) (map_zero f))).norm
  have rows : ∀ j ∈ (Finset.univ : Finset I), Integrable (fun x => ‖R j (v x)‖) :=
    fun j _ => int (R j)
  change (0 ≤ ∫ x, C * (∑ j, ‖R j (v x)‖) - ‖S (v x)‖) ↔
    (∫ x, ‖S (v x)‖) ≤ C * ∑ j, ∫ x, ‖R j (v x)‖
  rw [integral_sub ((integrable_finsetSum _ rows).const_mul C) (int S),
      integral_const_mul, integral_finsetSum _ rows, sub_nonneg]

/-- Apply a cube equivalence to whole-space compactly supported smooth
inputs. No common parity or extra regularity of the coefficient space
is needed for this passage. -/
theorem on_space {l : ι → List (Fin (d+1))} {row : ι → J} (hC : 0 ≤ C)
    (h : (∀ v ∈ family l row, 0 ≤ ∫ x, difference A b C e (v x) ∂waveCube (d+1)) ↔
      ∃ c : I → 𝕜, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j) :
    (∀ u : J → (Fin (d+1) → ℝ) → ℝ, (∀ r, ContDiff ℝ ∞ (u r) ∧ HasCompactSupport (u r)) →
      (∫ x, ‖b (e (array l row u x))‖) ≤ C * ∑ j, ∫ x, ‖A (e (array l row u x)) j‖) ↔
      ∃ c : I → 𝕜, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j := by
  constructor
  · intro whole
    apply h.mp
    rintro _ ⟨u,hu,rfl⟩
    have reg (r : J) : ContDiff ℝ ∞ (u r) ∧ HasCompactSupport (u r) :=
      ⟨(hu r).1,(hu r).2.1⟩
    have out (x : Fin (d+1) → ℝ) (hx : x ∉ univ.pi fun _ => Ioo 0 1) :
        difference A b C e (array l row u x) = 0 := by
      have z : array l row u x = 0 := by
        ext i
        exact image_eq_zero_of_notMem_tsupport (f := jet (l i) (u (row i)))
          (fun hs => hx ((hu (row i)).2.2 (tsupport_jet (l i) _ hs)))
      simp [z,difference]
    rw [waveCube,setIntegral_eq_integral_of_forall_compl_eq_zero out]
    exact (integral_difference A b C e reg).mpr (whole u reg)
  intro coeff u hu
  apply (integral_difference A b C e hu).mp
  exact integral_nonneg fun x => sub_nonneg.mpr ((factor A b C hC).mpr coeff (e (array l row u x)))

end Comparison
