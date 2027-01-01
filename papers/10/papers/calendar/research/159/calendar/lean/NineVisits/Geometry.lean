import NineVisits.Gram

/-!
Two elementary projection estimates. They use the normal equations for
mathlib's orthogonal projection, without a principal-angle eigensolver.
-/

noncomputable section
namespace NineVisits
open scoped RealInnerProductSpace

section Euclidean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem combination_sq (a b : V) (x y : ℝ) :
    ‖x • a + y • b‖ ^ 2 =
      x^2 * ⟪a, a⟫ + 2*x*y * ⟪a, b⟫ + y^2 * ⟪b, b⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a b]
  ring

theorem combination_inner (a b c d : V) (x y z w : ℝ) :
    ⟪x • a + y • b, z • c + w • d⟫ =
      x*z * ⟪a,c⟫ + x*w * ⟪a,d⟫ + y*z * ⟪b,c⟫ + y*w * ⟪b,d⟫ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  ring

variable [FiniteDimensional ℝ V]

theorem projection_identity (P : Submodule ℝ V) (u : V) :
    ⟪u, P.starProjection u⟫ = ‖P.starProjection u‖ ^ 2 := by
  have h := Submodule.starProjection_inner_eq_zero u _ (P.starProjection_apply_mem u)
  rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at h
  exact h

theorem projection_pair_bound (P Q : Submodule ℝ V)
    (h : ∀ p ∈ P, ∀ q ∈ Q, 50 * ⟪p, q⟫ ≤ 12 * (‖p‖^2 + ‖q‖^2)) (u : V) :
    ‖P.starProjection u‖^2 + ‖Q.starProjection u‖^2 ≤ 37/25 * ‖u‖^2 := by
  have hc := h _ (P.starProjection_apply_mem u) _ (Q.starProjection_apply_mem u)
  have hr := sq_nonneg ‖(37/25 : ℝ) • u - (P.starProjection u + Q.starProjection u)‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, inner_add_right,
    projection_identity, projection_identity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hr
  linarith only [hr, hc]

/-- A single test point in the plane gives a lower bound for the fitted energy. -/
theorem projection_test (P : Submodule ℝ V) (u p : V) (hp : p ∈ P) :
    3 * ⟪u, p⟫ - (9/4) * ‖p‖^2 ≤ ‖P.starProjection u‖^2 := by
  have ho := Submodule.starProjection_inner_eq_zero u p hp
  rw [inner_sub_left, sub_eq_zero] at ho
  have hs := sq_nonneg ‖P.starProjection u - (3/2 : ℝ) • p‖
  rw [norm_sub_sq_real, real_inner_smul_right, ← ho, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs] at hs
  linarith only [hs]

/-- Compare standard power at a nonzero direction. The quotient at zero is
defined as zero in Lean. The event equivalence below includes this case. -/
def power (P : Submodule ℝ V) (u : V) : ℝ := ‖P.starProjection u‖^2 / ‖u‖^2

def hit (P : Submodule ℝ V) : Set V := {u | 37/50 < power P u}

theorem hit_iff (P : Submodule ℝ V) (u : V) :
    u ∈ hit P ↔ 37/50 * ‖u‖^2 < ‖P.starProjection u‖^2 := by
  change 37/50 < ‖P.starProjection u‖^2 / ‖u‖^2 ↔ _
  by_cases hu : u = 0
  · norm_num [hu]
  exact lt_div_iff₀ (by positivity)

theorem hit_open (P : Submodule ℝ V) : IsOpen (hit P) := by
  have h : hit P = {u | 37/50 * ‖u‖^2 < ‖P.starProjection u‖^2} := Set.ext (hit_iff P)
  rw [h]
  exact isOpen_lt (by fun_prop) (by fun_prop)

theorem no_joint (P Q : Submodule ℝ V)
    (h : ∀ p ∈ P, ∀ q ∈ Q, 50 * ⟪p, q⟫ ≤ 12 * (‖p‖^2 + ‖q‖^2)) :
    Disjoint (hit P) (hit Q) := by
  refine Set.disjoint_left.mpr fun u hp hq => ?_
  linarith only [projection_pair_bound P Q h u, (hit_iff P u).mp hp, (hit_iff Q u).mp hq]

theorem joint_test (P Q : Submodule ℝ V) (p q : V)
    (hp : p ∈ P) (hq : q ∈ Q)
    (h1 : ‖p‖^2 = 320/9) (h2 : ‖q‖^2 = 324/9) (h3 : ⟪p,q⟫ = 156/9) :
    ‖p + q‖^2 = 956/9 ∧ (p + q) ∈ hit P ∩ hit Q := by
  have hn : ‖p + q‖^2 = 956/9 := by
    rw [norm_add_sq_real, h1, h2, h3]
    norm_num
  have hP := projection_test P (p+q) p hp
  have hQ := projection_test Q (p+q) q hq
  rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm p q, h1, h3] at hP
  rw [inner_add_left, real_inner_self_eq_norm_sq, h2, h3] at hQ
  refine ⟨hn, (hit_iff P _).mpr ?_, (hit_iff Q _).mpr ?_⟩ <;> linarith only [hn, hP, hQ]

end Euclidean
end NineVisits
