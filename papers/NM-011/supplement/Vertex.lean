import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Preorder.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Existence of an active nonsingular subsystem in Section 5. A feasible
point with a maximal set of tight inequalities exists by finiteness of
the row set. If the tight rows have a common null direction, move to the
first additional contact. The lower bounds on all coordinates exclude
nonconstant lines of feasible points. -/
open Matrix
noncomputable section
namespace Division

variable {ι n : Type*} [Fintype ι] [Fintype n]

-- If v annihilates the tight rows at x, no inequality can increase along
-- v. Otherwise a first contact would strictly enlarge the tight set.
private theorem no_increase (A : Matrix ι n ℝ) (b : ι → ℝ) (x : n → ℝ)
    (hx : ∀ i, A i ⬝ᵥ x ≤ b i)
    (maximal : ∀ y : n → ℝ, (∀ i, A i ⬝ᵥ y ≤ b i) →
      (∀ i, A i ⬝ᵥ x = b i → A i ⬝ᵥ y = b i) →
      ∀ i, A i ⬝ᵥ y = b i → A i ⬝ᵥ x = b i)
    (v : n → ℝ) (hv : ∀ i, A i ⬝ᵥ x = b i → A i ⬝ᵥ v = 0) :
    ∀ i, A i ⬝ᵥ v ≤ 0 := by
  classical
  intro i
  by_contra! pos
  let rising := Finset.univ.filter (fun j => 0 < A j ⬝ᵥ v)
  let time (j : ι) := (b j - A j ⬝ᵥ x) / (A j ⬝ᵥ v)
  have ne : rising.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,pos⟩⟩
  obtain ⟨r,hr,first⟩ := rising.exists_min_image time ne
  have dr := (Finset.mem_filter.mp hr).2
  have ht : 0 ≤ time r := div_nonneg (sub_nonneg.mpr (hx r)) dr.le
  let y := x + time r • v
  have eval (j : ι) : A j ⬝ᵥ y = A j ⬝ᵥ x + time r * (A j ⬝ᵥ v) := by
    rw [show y = x + time r • v from rfl,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have good (j : ι) : A j ⬝ᵥ y ≤ b j := by
    rw [eval]
    rcases le_or_gt (A j ⬝ᵥ v) 0 with d | d
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht d)).trans (hx j)
    have h := first j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,d⟩)
    exact (le_sub_iff_add_le'.mp ((le_div_iff₀ d).mp h))
  have keep (j : ι) (hj : A j ⬝ᵥ x = b j) : A j ⬝ᵥ y = b j := by
    rw [eval,hv j hj,mul_zero,add_zero,hj]
  have hit : A r ⬝ᵥ y = b r := by
    rw [eval]
    unfold time
    rw [div_mul_cancel₀ _ dr.ne',add_sub_cancel]
  exact dr.ne' (hv r (maximal y good keep r hit))

-- Any direction feasible for all positive times must be nonnegative in
-- every coordinate. Otherwise some coordinate can be moved to zero.
omit [Fintype ι] in
private theorem ray_nonneg (A : Matrix ι n ℝ) (b : ι → ℝ) (x : n → ℝ)
    (hx : ∀ i, A i ⬝ᵥ x ≤ b i)
    (lower : ∀ y : n → ℝ, (∀ i, A i ⬝ᵥ y ≤ b i) → ∀ j, 1 ≤ y j)
    (v : n → ℝ) (hv : ∀ i, A i ⬝ᵥ v ≤ 0) : ∀ j, 0 ≤ v j := by
  intro j
  by_contra! neg
  let t := x j / (-v j)
  have den := neg_pos.mpr neg
  have ht : 0 ≤ t := div_nonneg (zero_le_one.trans (lower x hx j)) den.le
  have good (i : ι) : A i ⬝ᵥ (x + t • v) ≤ b i := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (hv i))).trans (hx i)
  have one := lower _ good j
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at one
  have eq : t * (-v j) = x j := div_mul_cancel₀ _ den.ne'
  linarith only [one,eq]

variable [DecidableEq n]

-- Select an independent spanning subfamily of the rows and reindex it
-- by the column type using injectivity of the matrix action.
private theorem independent_rows (A : Matrix ι n ℝ) (inj : Function.Injective A.mulVecLin) :
    ∃ σ : n → ι, (A.submatrix σ id).det ≠ 0 := by
  obtain ⟨κ,r,hr,span,ind⟩ := exists_linearIndependent' ℝ A.row
  let _ : Fintype κ := Fintype.ofInjective r hr
  have card : Fintype.card n = Fintype.card κ := by
    rw [← finrank_span_eq_card ind,span,A.finrank_span_range_row,
      ← A.finrank_range_mulVecLin,LinearMap.finrank_range_of_inj inj,Module.finrank_pi]
  let e := Fintype.equivOfCardEq card
  refine ⟨r ∘ e,?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  exact ind.comp e e.injective

/-- Any nonempty system of finitely many weak linear inequalities whose
solutions satisfy xⱼ ≥ 1 has a point with n independent tight rows. -/
theorem vertex (A : Matrix ι n ℝ) (b : ι → ℝ)
    (feasible : ∃ x : n → ℝ, ∀ i, A i ⬝ᵥ x ≤ b i)
    (lower : ∀ x : n → ℝ, (∀ i, A i ⬝ᵥ x ≤ b i) → ∀ j, 1 ≤ x j) :
    ∃ x : n → ℝ, (∀ i, A i ⬝ᵥ x ≤ b i) ∧
      ∃ σ : n → ι, (A.submatrix σ id).det ≠ 0 ∧ ∀ j, A (σ j) ⬝ᵥ x = b (σ j) := by
  classical
  let S := {x : n → ℝ | ∀ i, A i ⬝ᵥ x ≤ b i}
  let tight (x : n → ℝ) := {i | A i ⬝ᵥ x = b i}
  obtain ⟨x,hx,maximal⟩ := Set.Finite.exists_maximalFor' tight S (Set.toFinite _) feasible
  have nn (v : n → ℝ) (hv : ∀ i, A i ⬝ᵥ x = b i → A i ⬝ᵥ v = 0) : ∀ j, 0 ≤ v j :=
    ray_nonneg A b x hx lower v (no_increase A b x hx
      (fun _ hy keep i hi => maximal hy (fun {i} hi => keep i hi) hi) v hv)
  let B := A.submatrix (fun i : tight x => i.val) id
  have inj : Function.Injective B.mulVecLin := by
    intro y z eq
    have zero (i : ι) (hi : i ∈ tight x) : A i ⬝ᵥ (y-z) = 0 := by
      rw [dotProduct_sub,sub_eq_zero]
      exact congrFun eq ⟨i,hi⟩
    have rev (i : ι) (hi : i ∈ tight x) : A i ⬝ᵥ -(y-z) = 0 := by
      rw [dotProduct_neg,zero i hi,neg_zero]
    apply sub_eq_zero.mp
    exact le_antisymm (neg_nonneg.mp (nn _ rev)) (nn _ zero)
  obtain ⟨r,hr⟩ := independent_rows B inj
  exact ⟨x,hx,fun j => (r j).val,hr,fun j => (r j).property⟩

end Division
#print axioms Division.vertex
