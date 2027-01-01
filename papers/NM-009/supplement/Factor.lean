import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Ring

/-! The sharp Hahn–Banach step for both real and complex scalars. -/
open Module
namespace Comparison
variable {𝕜 E I : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Fintype I]

theorem factor (A : E →ₗ[𝕜] (I → 𝕜)) (b : E →ₗ[𝕜] 𝕜) (C : ℝ) (hC : 0 ≤ C) :
    (∀ x, ‖b x‖ ≤ C * ∑ j, ‖A x j‖) ↔
    ∃ c : I → 𝕜, (∀ j, ‖c j‖ ≤ C) ∧ ∀ x, b x = ∑ j, c j * A x j := by
  classical
  constructor
  · intro h
    have ker : LinearMap.ker A ≤ LinearMap.ker b := by
      intro x hx
      have u := h x
      rw [LinearMap.mem_ker.mp hx] at u
      simpa [LinearMap.mem_ker] using u
    let f : Dual 𝕜 (LinearMap.range A) :=
      ((LinearMap.ker A).liftQ b ker).comp A.quotKerEquivRange.symm.toLinearMap
    have val (x : E) (hx : A x ∈ LinearMap.range A) : f ⟨A x,hx⟩ = b x := by
      simp only [f,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
        LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    let p : Seminorm 𝕜 (I → 𝕜) := Seminorm.of (fun v => C * ∑ j, ‖v j‖)
      (by
        intro u v
        rw [← mul_add,← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => norm_add_le (u j) (v j)) hC)
      (by
        intro t v
        simp only [Pi.smul_apply,smul_eq_mul,norm_mul,← Finset.mul_sum]
        ring)
    have sub : ∀ z : LinearMap.range A, ‖f z‖ ≤ p z := by
      rintro ⟨_,⟨x,rfl⟩⟩
      change ‖f ⟨A x, LinearMap.mem_range_self A x⟩‖ ≤ p (A x)
      rw [val]
      exact h x
    obtain ⟨g,eq,le⟩ := Dual.exists_extension_of_le_seminorm (LinearMap.range A) f sub
    let e : I → I → 𝕜 := fun i j => if i=j then 1 else 0
    refine ⟨fun j => g (e j),?_,?_⟩
    · intro i
      apply (le (e i)).trans
      change C * ∑ j, ‖e i j‖ ≤ C
      simp [e,apply_ite norm]
    intro x
    have ext : g (A x) = b x :=
      (eq ⟨A x,LinearMap.mem_range_self A x⟩).trans (val _ _)
    have dec : (∑ j, A x j • e j) = A x := by
      ext i
      simp [Finset.sum_apply,e, mul_ite]
    rw [← ext]
    conv_lhs => rw [← dec, map_sum]
    simp only [map_smul,smul_eq_mul,mul_comm]
  rintro ⟨c,hc,h⟩ x
  rw [h,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

end Comparison
#print axioms Comparison.factor
