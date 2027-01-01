import Family
import Relabel
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
open Filter Topology Polynomial
noncomputable section
namespace Division.Parameter
open Degree

/-! The sharp degree in the original ordered formula. For dimension two
take the exponents (2,2) and generators (3,0),(0,4). For n+3 use the
target of all ones. All nonnegative generators and the absence of a
dividing generator are checked in Family. -/

theorem planar : tau pair = 1/2 ∧ (minpoly ℚ (tau pair)).natDegree = 1 := by
  have h := of_reduced_least pair_ne (t := 1/2) (by norm_num) (by norm_num) pair_least
  exact ⟨h,by rw [h]; exact pair_degree⟩

theorem family_threshold (n : ℕ) :
    ∃ q, Root (n+3) q ∧ tau (family n) = 1-q ∧
      (minpoly ℚ (tau (family n))).natDegree = n+2 := by
  obtain ⟨q,h,_,lo,deg⟩ := sharp_family (d := n+3) (by omega)
  have eq : reduced (family n) (family_ne n) = Feasible (n+3) := by
    ext p
    exact family_iff n p
  have exactValue := of_reduced_least (family_ne n) (sub_pos.mpr h.2.1)
    (sub_lt_self (1:ℝ) h.1) (by rwa [eq])
  refine ⟨q,h,exactValue,?_⟩
  rw [exactValue]
  exact deg

/-- The target and all the generators are included explicitly. The entries
of the differences are computed by subtraction in the integers. -/
theorem sharp_examples (n : ℕ) :
    let a := fun k j => (1 : ℤ) - (generator n k j : ℤ)
    (∀ k j, generator n k j ≤ 2) ∧ (∀ k, ¬ ∀ j, generator n k j ≤ 1) ∧
      0 < tau a ∧ tau a < 1 ∧ IsAlgebraic ℚ (tau a) ∧
        (minpoly ℚ (tau a)).natDegree = n+2 := by
  dsimp only
  have eq : (fun k j => (1 : ℤ) - (generator n k j : ℤ)) = family n :=
    funext (fun k => funext (generator_difference n k))
  rw [eq]
  obtain ⟨q,h,hq,d⟩ := family_threshold n
  exact ⟨generator_bound n, no_divisor n, hq.symm ▸ sub_pos.mpr h.2.1,
    hq.symm ▸ sub_lt_self _ h.1, (degree (by omega) (family n)).1, d⟩

theorem irrational_step (n : ℕ) : Irrational (tau (family n)) := by
  obtain ⟨_,_,_,deg⟩ := family_threshold n
  by_contra h
  obtain ⟨r,eq⟩ := exists_rat_of_not_irrational h
  rw [show tau (family n) = algebraMap ℚ ℝ r by simpa using eq,
    minpoly.eq_X_sub_C, natDegree_X_sub_C] at deg
  omega

/-- It suffices to take n with (1−δ)^n < 2δ. The root equation then
excludes a step of size δ or larger. -/
theorem small_step {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, 0 < tau (family n) ∧ tau (family n) < ε := by
  let δ := min ε (1/2)
  have hδ : 0 < δ := lt_min pos (by norm_num)
  have sδ : 0 ≤ 1 - δ := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  obtain ⟨n,hpow⟩ := exists_pow_lt_of_lt_one (show 0 < 2*δ by positivity)
    (sub_lt_self (1:ℝ) hδ)
  obtain ⟨q,⟨h0,h1,eq⟩,hq,_⟩ := family_threshold n
  refine ⟨n,?_,?_⟩
  · rw [hq]; exact sub_pos.mpr h1
  rw [hq]
  apply lt_of_lt_of_le _ (show δ ≤ ε from min_le_left _ _)
  by_contra! h
  have hq' : q ≤ 1-δ := by linarith
  have high := (pow_le_pow_left₀ h0.le hq' (n+3-1)).trans
    (pow_le_pow_of_le_one sδ (sub_le_self _ hδ.le) (show n ≤ n+3-1 by omega))
  linarith only [high,h,hpow,eq]

end Division.Parameter
#print axioms Division.Parameter.planar
#print axioms Division.Parameter.family_threshold
#print axioms Division.Parameter.sharp_examples
#print axioms Division.Parameter.irrational_step
#print axioms Division.Parameter.small_step
