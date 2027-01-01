module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Principal bases and actual projection lengths

Take the singular values of the restriction of orthogonal projection from
one subspace to the other. Extend the normalized images at the positive
indices to a basis in the target. The zero singular values impose no
condition on the choice of the remaining basis vectors.
-/
@[expose] public section
noncomputable section
namespace CalendarLaw
open Module LinearMap
open scoped RealInnerProductSpace

variable {d k : ℕ}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Plane (d : ℕ) := Submodule ℝ (Space d)

/-- The map whose singular values are the principal cosines. -/
def projectBetween (P Q : Plane d) : P →ₗ[ℝ] Q :=
  Q.orthogonalProjectionOnto.toLinearMap.comp P.subtype

def cosines (k : ℕ) (P Q : Plane d) (i : Fin k) : ℝ :=
  (projectBetween P Q).singularValues i

theorem between_svd {P Q : Plane d} (hp : finrank ℝ P = k) (hq : finrank ℝ Q = k) :
    ∃ (p : OrthonormalBasis (Fin k) ℝ P) (q : OrthonormalBasis (Fin k) ℝ Q),
      (∀ i, cosines k P Q i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ i j, ⟪(p i : Space d), (q j : Space d)⟫ =
        if i=j then cosines k P Q i else 0 := by
  let T := projectBetween P Q
  let a := cosines k P Q
  let p := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hp
  have ha (i : Fin k) : 0 ≤ a i := T.singularValues_nonneg i
  have cross (i j : Fin k) :
      ⟪T (p i), T (p j)⟫ = if i = j then (a i)^2 else 0 := by
    rw [← T.adjoint_inner_left, ← LinearMap.comp_apply,
      T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hp i,
      ← T.sq_singularValues_fin hp i]
    change ⟪((a i)^2) • p i, p j⟫ = _
    rw [real_inner_smul_left (p i) (p j) (a i ^ 2), p.inner_eq_ite]
    split <;> simp
  have lengths (i : Fin k) : ‖T (p i)‖ = a i := by
    have eq := cross i i
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at eq
    exact (sq_eq_sq₀ (norm_nonneg _) (ha i)).mp eq
  have bounds (i : Fin k) : a i ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨ha i, ?_⟩
    rw [← lengths i]
    exact (Q.norm_starProjection_apply_le (p i)).trans (p.orthonormal.1 i).le
  let A := {i : Fin k | a i ≠ 0}
  let f (i : Fin k) := (a i)⁻¹ • T (p i)
  have normed : Orthonormal ℝ (A.domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(a i.val)⁻¹ • T (p i.val), (a j.val)⁻¹ • T (p j.val)⟫ = _
    rw [real_inner_smul_left (T (p i.val)) ((a j.val)⁻¹ • T (p j.val)) ((a i.val)⁻¹),
      real_inner_smul_right (T (p i.val)) (T (p j.val)) ((a j.val)⁻¹), cross]
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hi : a i.val ≠ 0 := i.property
      field_simp
    · rw [ite_eq_right (mt Subtype.ext e), ite_eq_right e, mul_zero, mul_zero]
  obtain ⟨q, agree⟩ := normed.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hq)
  have image (i : Fin k) : T (p i) = a i • q i := by
    by_cases h : a i = 0
    · rw [h, zero_smul]
      exact norm_eq_zero.mp ((lengths i).trans h)
    rw [agree i h]
    exact (smul_inv_smul₀ h (T (p i))).symm
  refine ⟨p, q, bounds, fun i j => ?_⟩
  rw [← Q.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪T (p i), q j⟫ = _
  rw [image, real_inner_smul_left (q i) (q j) (a i), q.inner_eq_ite]
  split <;> simp [a]

theorem ambient_basis {P : Plane d} (p : OrthonormalBasis (Fin k) ℝ P) :
    Orthonormal ℝ (fun i => (p i : Space d)) := by
  rw [orthonormal_iff_ite]
  exact p.inner_eq_ite

theorem projection_energy {P : Plane d} (p : OrthonormalBasis (Fin k) ℝ P) (x : Space d) :
    ∑ i, ⟪(p i : Space d), x⟫ ^ 2 = ‖P.starProjection x‖^2 := by
  have h := p.sum_sq_norm_inner_right (P.orthogonalProjectionOnto x)
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Real.norm_eq_abs, sq_abs] at h
  exact h

theorem cosine_order (P Q : Plane d) :
    (List.ofFn (cosines k P Q)).Pairwise (· ≥ ·) := by
  rw [List.pairwise_ofFn]
  intro i j hij
  exact (projectBetween P Q).singularValues_antitone (Fin.le_def.mp hij.le)

end CalendarLaw
