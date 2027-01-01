import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Algebra.Rat

/-! Section 5, the upper degree bound. A determinant can use a parameter
at most once per affine column, including in a bordered matrix. A finite
sign test must change at the infimum, even when the feasible set omits it.
Vertex, Cramer and Parameter supply the finite tests in the application. -/
open Polynomial Filter Topology
noncomputable section
namespace Division.Minors

/-- A square polynomial matrix with at most d-1 affine columns, all others
constant. In particular, adding a constant right-hand-side column to the
bordered determinant does not increase the bound. The zero polynomial is
allowed in any entry and as the determinant itself. -/
theorem determinant_degree {n : Type*} [Fintype n] [DecidableEq n] {d : ℕ}
    (A : Matrix n n ℚ[X]) (cols : Finset n) (hc : cols.card ≤ d-1)
    (affine : ∀ i j, j ∈ cols → (A i j).natDegree ≤ 1)
    (constant : ∀ i j, j ∉ cols → (A i j).natDegree = 0) :
    A.det.natDegree ≤ d-1 := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  apply (natDegree_prod_le _ _).trans
  have trim := Finset.sum_subset (f:=fun j => (A (σ j) j).natDegree)
    (Finset.subset_univ cols) (fun j _ hj => constant _ j hj)
  rw [← trim]
  refine (Finset.sum_le_card_nsmul cols _ 1 (fun j hj => affine _ j hj)).trans ?_
  simpa using hc

/-- Membership is determined by the signs of finitely many polynomial
tests. This allows arbitrary Boolean combinations, including strict or
weak inequalities, and identically zero tests. -/
def SignDetermined (S : Set ℝ) (P : Finset ℚ[X]) : Prop :=
  ∀ x y : ℝ, (∀ p ∈ P, Real.sign (aeval x p) = Real.sign (aeval y p)) →
    (x ∈ S ↔ y ∈ S)

private theorem locally_fixed (p : ℚ[X]) (x : ℝ) (h : p ≠ 0 → aeval x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, Real.sign (aeval y p) = Real.sign (aeval x p) := by
  by_cases z : p = 0
  · subst p
    simp
  have cont := p.continuousAt_aeval (a:=x)
  rcases lt_or_gt_of_ne (h z) with neg | pos
  · filter_upwards [cont.eventually (gt_mem_nhds neg)] with y hy
    exact (Real.sign_of_neg hy).trans (Real.sign_of_neg neg).symm
  filter_upwards [cont.eventually (lt_mem_nhds pos)] with y hy
  exact (Real.sign_of_pos hy).trans (Real.sign_of_pos pos).symm

variable {S : Set ℝ} {P : Finset ℚ[X]}

/-- If no nonzero test vanished at the infimum, the same signs would
occur at a feasible point and a point strictly below the infimum. -/
theorem infimum_root (ne : S.Nonempty) (bd : BddBelow S) (test : SignDetermined S P) :
    ∃ p ∈ P, p ≠ 0 ∧ aeval (sInf S) p = 0 := by
  by_contra no
  have stable : ∀ᶠ x in 𝓝 (sInf S),
      ∀ p ∈ P, Real.sign (aeval x p) = Real.sign (aeval (sInf S) p) := by
    apply (eventually_all_finset P).mpr
    intro p hp
    exact locally_fixed p _ (fun nz eq => no ⟨p,hp,nz,eq⟩)
  obtain ⟨a,b,⟨ha,hb⟩,fixed⟩ := mem_nhds_iff_exists_Ioo_subset.mp stable
  obtain ⟨x,hx,xb⟩ := exists_lt_of_csInf_lt ne hb
  obtain ⟨y,ay,ys⟩ := exists_between ha
  have left := fixed (show y ∈ Set.Ioo a b from ⟨ay,ys.trans hb⟩)
  have right := fixed (show x ∈ Set.Ioo a b from ⟨ha.trans_le (csInf_le bd hx),xb⟩)
  have hy := (test x y (fun p hp => (right p hp).trans (left p hp).symm)).mp hx
  exact (not_le.mpr ys) (csInf_le bd hy)

/-- The minimal polynomial over the rationals divides the nonzero test
that vanishes at the infimum. -/
theorem infimum_degree {N : ℕ} (ne : S.Nonempty) (bd : BddBelow S)
    (test : SignDetermined S P) (bound : ∀ p ∈ P, p.natDegree ≤ N) :
    IsAlgebraic ℚ (sInf S) ∧ (minpoly ℚ (sInf S)).natDegree ≤ N := by
  obtain ⟨p,hp,nz,root⟩ := infimum_root ne bd test
  exact ⟨⟨p,nz,root⟩,(natDegree_le_of_dvd (minpoly.dvd ℚ _ root) nz).trans (bound p hp)⟩

/-- The tests admitted by the dimension-d argument. The first branch
covers separate affine conditions from the last scale. The matrix size
in the second branch may vary among tests. -/
def DegreeTest (d : ℕ) (p : ℚ[X]) : Prop :=
  p.natDegree ≤ 1 ∨ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ[X]) (cols : Finset (Fin m)),
    p = A.det ∧ cols.card ≤ d-1 ∧
    (∀ i j, j ∈ cols → (A i j).natDegree ≤ 1) ∧
    (∀ i j, j ∉ cols → (A i j).natDegree = 0)

/-- Conditional upper bound for the infimum of a feasible parameter set
described by the indicated determinants and separate affine tests. -/
theorem upper_degree {d : ℕ} (hd : 2 ≤ d) (ne : S.Nonempty) (bd : BddBelow S)
    (test : SignDetermined S P) (rows : ∀ p ∈ P, DegreeTest d p) :
    IsAlgebraic ℚ (sInf S) ∧ (minpoly ℚ (sInf S)).natDegree ≤ d-1 := by
  apply infimum_degree ne bd test
  intro p hp
  rcases rows p hp with low | ⟨m,A,cols,rfl,hc,affine,constant⟩
  · exact low.trans (by omega)
  exact determinant_degree A cols hc affine constant

end Division.Minors
#print axioms Division.Minors.determinant_degree
#print axioms Division.Minors.infimum_root
#print axioms Division.Minors.upper_degree
