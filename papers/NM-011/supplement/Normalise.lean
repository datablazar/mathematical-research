import First
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sum

/-! The Section 5 reduction for one fixed order of n+1 coordinates.
Divide by the last positive weight and move the last column to the
right-hand side. For each admissible nonfinal scale, only its own
coefficient depends on the parameter. The final scale gives a separate
scalar test. No strict separation of consecutive weights is required. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace Division
open First

/-- One adjacent comparison per pair of successive weights, then one row
per generator and nonfinal scale. Inadmissible rows are zero. -/
abbrev Rows (n : ℕ) (κ : Type*) := Fin n ⊕ (κ × Fin n)

namespace Normalise
variable {n : ℕ} {κ : Type*}

private def extend (x : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (α:=fun _ => ℝ) x 1

private theorem last_one (x : Fin n → ℝ) : extend x (Fin.last n) = 1 := by
  rw [extend,Fin.snoc_last]

private def act (r : Fin (n+1) → ℚ[X]) (t : ℝ) (w : Fin (n+1) → ℝ) : ℝ :=
  ∑ j, aeval t (r j) * w j

private def ordering (i : Fin n) (j : Fin (n+1)) : ℚ[X] :=
  (if j = i.succ then 1 else 0) - (if j = i.castSucc then 1 else 0)

private theorem ordering_degree (i : Fin n) (j : Fin (n+1)) :
    (ordering i j).natDegree = 0 := by
  unfold ordering
  apply Nat.eq_zero_of_le_zero
  apply (natDegree_sub_le _ _).trans
  apply max_le <;> split <;> simp

private theorem ordering_test (w : Fin (n+1) → ℝ) (t : ℝ) (i : Fin n) :
    act (ordering i) t w ≤ 0 ↔ w i.succ ≤ w i.castSucc := by
  simp only [act,ordering,aeval_sub,apply_ite (aeval t : ℚ[X] → ℝ),map_one,map_zero,sub_mul,
    ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sub_nonpos]

private def prefixSum (a : Fin (n+1) → ℤ) (i : Fin (n+1)) : ℚ :=
  ∑ j ∈ Iio i, (a j : ℚ)

private def scale (a : Fin (n+1) → ℤ) (i j : Fin (n+1)) : ℚ[X] :=
  if Admissible a i then
    (if i ≤ j then C (a j : ℚ) else 0) +
      (if j = i then C (prefixSum a i) - X else 0)
  else 0

private theorem scale_degree (a : Fin (n+1) → ℤ) (i j : Fin (n+1)) :
    (scale a i j).natDegree ≤ 1 := by
  unfold scale
  split
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · split <;> simp
    split
    · apply (natDegree_sub_le _ _).trans
      simp
    simp
  simp

private theorem scale_constant (a : Fin (n+1) → ℤ) (i : Fin n) :
    (scale a i.castSucc (Fin.last n)).natDegree = 0 := by
  simp only [scale,Fin.le_last,ite_true,ite_eq_right i.castSucc_ne_last.symm,add_zero]
  split <;> simp

private theorem scale_test (a : Fin (n+1) → ℤ) (w : Fin (n+1) → ℝ)
    (hw : ∀ j, 0 < w j) (t : ℝ) (i : Fin (n+1)) :
    act (scale a i) t w ≤ 0 ↔ (Admissible a i → Q a w i ≤ t) := by
  by_cases ad : Admissible a i
  · have tail : univ.filter (fun j => i ≤ j) = Ici i := by ext j; simp
    have ev : aeval t (C (prefixSum a i)) = Delta a i := by
      simp [prefixSum,Delta]
    have main : act (scale a i) t w = (Q a w i - t) * w i := by
      unfold act
      simp only [scale,ite_eq_left ad,aeval_add,apply_ite (aeval t : ℚ[X] → ℝ),aeval_sub,ev,aeval_X,map_zero,
        add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      rw [← sum_filter,tail]
      simp only [Q,sub_mul,add_mul,sum_mul,mul_assoc,div_mul_cancel₀ _ (hw i).ne']
      simp
      ring
    rw [main,sub_mul,sub_nonpos,mul_le_mul_iff_of_pos_right (hw i)]
    simp [ad]
  simp [act,scale,ad]

private theorem last_test (a : Fin (n+1) → ℤ) (w : Fin (n+1) → ℝ)
    (hw : ∀ j, 0 < w j) (last : w (Fin.last n) = 1) (t : ℝ) :
    aeval t (scale a (Fin.last n) (Fin.last n)) ≤ 0 ↔
      (Admissible a (Fin.last n) → Q a w (Fin.last n) ≤ t) := by
  rw [← scale_test a w hw]
  unfold act
  rw [sum_eq_single_of_mem (Fin.last n) (mem_univ _),last,mul_one]
  intro j _ ne
  have lt : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) ne
  simp [scale,ne,not_le.mpr lt]

variable (a : κ → Fin (n+1) → ℤ)

private def row : Rows n κ → Fin (n+1) → ℚ[X]
  | .inl i => ordering i
  | .inr (k,i) => scale (a k) i.castSucc

private def coeffs : Matrix (Rows n κ) (Fin n) ℚ[X] :=
  Matrix.of fun r j => row a r j.castSucc

private def rhs (r : Rows n κ) : ℚ[X] := -(row a r (Fin.last n))

private theorem coeffs_degree (r : Rows n κ) (j : Fin n) :
    (coeffs a r j).natDegree ≤ 1 := by
  rcases r with i | ⟨k,i⟩
  · exact (ordering_degree i j.castSucc).le.trans zero_le_one
  exact scale_degree (a k) i.castSucc j.castSucc

private theorem rhs_degree (r : Rows n κ) : (rhs a r).natDegree = 0 := by
  rw [rhs,natDegree_neg]
  rcases r with i | ⟨k,i⟩
  · exact ordering_degree i (Fin.last n)
  exact scale_constant (a k) i

-- The final weight is one, so its coefficient moves to the right side.
private theorem row_iff (t : ℝ) (x : Fin n → ℝ) (r : Rows n κ) :
    ((coeffs a).map (aeval t)) r ⬝ᵥ x ≤ aeval t (rhs a r) ↔
      act (row a r) t (extend x) ≤ 0 := by
  rw [act,Fin.sum_univ_castSucc,last_one,mul_one]
  simp only [dotProduct,Matrix.map_apply,coeffs,Matrix.of_apply,extend,Fin.snoc_castSucc,
    rhs,aeval_neg,le_neg_iff_add_nonpos_right]

private theorem ordered (t : ℝ) (x : Fin n → ℝ)
    (h : ∀ r, ((coeffs a).map (aeval t)) r ⬝ᵥ x ≤ aeval t (rhs a r)) :
    Antitone (extend x) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i
  exact (ordering_test (extend x) t i).mp ((row_iff a t x (.inl i)).mp (h _))

private theorem one_le (x : Fin n → ℝ) (h : Antitone (extend x)) (i : Fin (n+1)) :
    1 ≤ extend x i :=
  (last_one x).symm.le.trans (h (Fin.le_last i))

private theorem lower (t : ℝ) (x : Fin n → ℝ)
    (h : ∀ r, ((coeffs a).map (aeval t)) r ⬝ᵥ x ≤ aeval t (rhs a r)) :
    ∀ j, 1 ≤ x j := by
  intro j
  simpa only [extend,Fin.snoc_castSucc] using one_le x (ordered a t x h) j.castSucc

variable [Fintype κ]

private def tests : Finset ℚ[X] :=
  univ.image fun k => scale (a k) (Fin.last n) (Fin.last n)

private theorem tests_degree : ∀ p ∈ tests a, p.natDegree ≤ 1 := by
  intro p hp
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  exact scale_degree _ _ _

private theorem fixed_last_iff (t : ℝ) (x : Fin n → ℝ) :
    ((∀ p ∈ tests a, aeval t p ≤ 0) ∧
      ∀ r, ((coeffs a).map (aeval t)) r ⬝ᵥ x ≤ aeval t (rhs a r)) ↔
    Antitone (extend x) ∧ (∀ i, 0 < extend x i) ∧
      ∀ k i, Admissible (a k) i → Q (a k) (extend x) i ≤ t := by
  constructor
  · rintro ⟨separate,rows⟩
    have ord := ordered a t x rows
    have pos (i : Fin (n+1)) : 0 < extend x i := zero_lt_one.trans_le (one_le x ord i)
    refine ⟨ord,pos,?_⟩
    intro k i
    refine Fin.lastCases ?_ ?_ i
    · apply (last_test (a k) (extend x) pos (last_one x) t).mp
      exact separate _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩)
    intro j
    apply (scale_test (a k) (extend x) pos t j.castSucc).mp
    exact (row_iff a t x (.inr (k,j))).mp (rows _)
  rintro ⟨ord,pos,bound⟩
  constructor
  · intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    exact (last_test (a k) (extend x) pos (last_one x) t).mpr (bound k _)
  intro r
  apply (row_iff a t x r).mpr
  rcases r with i | ⟨k,i⟩
  · exact (ordering_test _ t i).mpr (Fin.antitone_iff_succ_le.mp ord i)
  exact (scale_test (a k) (extend x) pos t i.castSucc).mpr (bound k _)

private theorem feasibility (t : ℝ) :
    (∃ w : Fin (n+1) → ℝ, Antitone w ∧ (∀ i, 0 < w i) ∧
      ∀ k i, Admissible (a k) i → Q (a k) w i ≤ t) ↔
    (∀ p ∈ tests a, aeval t p ≤ 0) ∧
      ∃ x : Fin n → ℝ, ∀ r, ((coeffs a).map (aeval t)) r ⬝ᵥ x ≤ aeval t (rhs a r) := by
  constructor
  · rintro ⟨w,ord,pos,bound⟩
    let v (i : Fin (n+1)) := w i / w (Fin.last n)
    have h := pos (Fin.last n)
    have e : extend (Fin.init v) = v := by
      have last : v (Fin.last n) = 1 := div_self h.ne'
      rw [extend,← last,Fin.snoc_init_self]
    have scaled : Antitone (extend (Fin.init v)) ∧ (∀ i, 0 < extend (Fin.init v) i) ∧
        ∀ k i, Admissible (a k) i → Q (a k) (extend (Fin.init v)) i ≤ t := by
      rw [e]
      refine ⟨fun _ _ le => div_le_div_of_nonneg_right (ord le) h.le,
        fun i => div_pos (pos i) h,?_⟩
      intro k i ad
      simpa only [Q,v,div_div_div_cancel_right₀ h.ne'] using bound k i ad
    obtain ⟨final,rows⟩ := (fixed_last_iff a t (Fin.init v)).mpr scaled
    exact ⟨final,Fin.init v,rows⟩
  rintro ⟨final,x,rows⟩
  exact ⟨extend x,(fixed_last_iff a t x).mp ⟨final,rows⟩⟩

end Normalise
open Normalise

/-- Uniform affine reduction of the ordered positive-weight system,
valid for every real parameter t. The matrix, right-hand side and list
of final-scale tests are chosen independently of t. -/
theorem normalise {n : ℕ} {κ : Type*} [Fintype κ] (a : κ → Fin (n+1) → ℤ) :
    ∃ (A : Matrix (Rows n κ) (Fin n) ℚ[X]) (b : Rows n κ → ℚ[X]) (L : Finset ℚ[X]),
      (∀ i j, (A i j).natDegree ≤ 1) ∧
      (∀ i, (b i).natDegree = 0) ∧
      (∀ p ∈ L, p.natDegree ≤ 1) ∧
      (∀ t : ℝ, ∀ x : Fin n → ℝ,
        (∀ i, (A.map (aeval t)) i ⬝ᵥ x ≤ aeval t (b i)) → ∀ j, 1 ≤ x j) ∧
      ∀ t : ℝ, (∃ w : Fin (n+1) → ℝ, Antitone w ∧ (∀ i, 0 < w i) ∧
        ∀ k i, Admissible (a k) i → Q (a k) w i ≤ t) ↔
      (∀ p ∈ L, aeval t p ≤ 0) ∧
        ∃ x : Fin n → ℝ, ∀ i, (A.map (aeval t)) i ⬝ᵥ x ≤ aeval t (b i) :=
  ⟨coeffs a,rhs a,tests a,coeffs_degree a,rhs_degree a,tests_degree a,
    lower a,feasibility a⟩

end Division
#print axioms Division.normalise
