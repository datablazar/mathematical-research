import Projection
import Mathlib.Data.Finset.Max

/-! The resolved space comprises exactly the vectors which vanish
on the remaining coordinates. -/
noncomputable section
namespace Reduction
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axis (i : ι) : ι → ℝ := fun j => if j=i then 1 else 0
def removed (S : Finset ι) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ j ∈ S, x j = 0}
  add_mem' := by intro a b ha hb j h; simp [ha j h,hb j h]
  zero_mem' := by intro j _; rfl
  smul_mem' := by intro c a ha j h; simp [ha j h]

omit [Fintype ι] in
theorem erase (S : Finset ι) (i : ι) :
    removed (S.erase i) = removed S ⊔ Submodule.span ℝ {axis i} := by
  apply le_antisymm
  · intro x hx
    refine Submodule.mem_sup.mpr ⟨x-x i • axis i,?_,x i • axis i,
      Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩
    intro j hj
    by_cases h : j=i
    · simp [axis,h]
    simp [axis,h,hx j (Finset.mem_erase.mpr ⟨h,hj⟩)]
  apply sup_le
  · exact fun _ hx j hj => hx j (Finset.mem_of_mem_erase hj)
  apply Submodule.span_le.mpr
  rintro _ (rfl : _ = axis i)
  intro j h
  exact ite_eq_right (Finset.mem_erase.mp h).1

end Reduction
