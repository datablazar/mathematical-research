module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Congruence of finite real configurations

The Gram matrix determines the norm of every linear combination, including
those of norm zero. A map sending one family to the other therefore descends
to the span even for dependent families. Extend the resulting isometry to
the full Euclidean space.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open scoped RealInnerProductSpace

/-- Equal Gram entries suffice for an ambient isometry, with no rank assumption. -/
theorem congruent {d : ℕ} {ι : Type} [Fintype ι] (x y : ι → EuclideanSpace ℝ (Fin d))
    (h : ∀ i j, ⟪x i, x j⟫ = ⟪y i, y j⟫) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ i, U (x i) = y i := by
  classical
  let A := Fintype.linearCombination ℝ x
  let B := Fintype.linearCombination ℝ y
  have hn (c : ι → ℝ) : ‖A c‖ = ‖B c‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [A, B, Fintype.linearCombination_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  have hk : LinearMap.ker A.rangeRestrict ≤ LinearMap.ker B := by
    rw [LinearMap.ker_rangeRestrict]
    intro c hc
    rw [LinearMap.mem_ker, ← norm_eq_zero, ← hn, LinearMap.mem_ker.mp hc, norm_zero]
  let L : A.range →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.liftOfSurjective A.surjective_rangeRestrict ⟨B, hk⟩
  have hL (c : ι → ℝ) : L (A.rangeRestrict c) = B c :=
    LinearMap.equivOfSurjective_apply A.surjective_rangeRestrict hk
  let V : A.range →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toLinearMap := L
      norm_map' := by
        intro z
        obtain ⟨c, rfl⟩ := A.surjective_rangeRestrict z
        rw [hL]
        exact (hn c).symm }
  have hV (c : ι → ℝ) : V.extend (A c) = B c :=
    (V.extend_apply (A.rangeRestrict c)).trans (hL c)
  refine ⟨V.extend.toLinearIsometryEquiv rfl, ?_⟩
  intro i
  rw [LinearIsometry.toLinearIsometryEquiv_apply]
  simpa only [A, B, Fintype.linearCombination_apply_single, one_smul] using
    hV (Pi.single i 1)

/-- Equal cross inner products determine an ordered pair of orthonormal frames
up to a single ambient isometry, even when their spans intersect. -/
theorem congruent_frames {d k : ℕ} (P Q R S : Fin k → EuclideanSpace ℝ (Fin d))
    (hP : Orthonormal ℝ P) (hQ : Orthonormal ℝ Q) (hR : Orthonormal ℝ R)
    (hS : Orthonormal ℝ S) (h : ∀ i j, ⟪P i, Q j⟫ = ⟪R i, S j⟫) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      (∀ i, U (P i) = R i) ∧ (∀ i, U (Q i) = S i) := by
  have hg : ∀ i j, ⟪Sum.elim P Q i, Sum.elim P Q j⟫ = ⟪Sum.elim R S i, Sum.elim R S j⟫ := by
    rintro (i | i) (j | j)
    · exact (orthonormal_iff_ite.mp hP i j).trans (orthonormal_iff_ite.mp hR i j).symm
    · exact h i j
    · exact (real_inner_comm (P j) (Q i)).trans ((h j i).trans (real_inner_comm (S i) (R j)))
    · exact (orthonormal_iff_ite.mp hQ i j).trans (orthonormal_iff_ite.mp hS i j).symm
  obtain ⟨U, hU⟩ := congruent (Sum.elim P Q) (Sum.elim R S) hg
  exact ⟨U, fun i => hU (.inl i), fun i => hU (.inr i)⟩

end CalendarLaw
