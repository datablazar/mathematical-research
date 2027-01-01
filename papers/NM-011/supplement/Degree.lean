import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Int

/-! The sharp examples of Section 5 in dimension d ≥ 3. We start with the
max inequalities after the first-differing-index reduction. Family and Relabel connect these conditions to
the ordered problem. Parameter proves the general degree bound. -/
noncomputable section
namespace Division.Degree

/-- The weights are indexed from 0 through d-1 in original coordinate order.
Values beyond that range are ignored. The first inequalities correspond to
eᵢ − eᵢ₊₁, the last to −e₀ + e₁ + e_{d−1}. -/
def Constraints (d : ℕ) (p : ℝ) (w : ℕ → ℝ) : Prop :=
  (∀ i < d, 0 < w i) ∧
  (∀ i, i + 1 < d → w i - w (i+1) ≤ p * max (w i) (w (i+1))) ∧
  -w 0 + w 1 + w (d-1) ≤ p * max (w 0) (max (w 1) (w (d-1)))

def Feasible (d : ℕ) : Set ℝ := {p | ∃ w, Constraints d p w}

def Root (d : ℕ) (q : ℝ) : Prop := 0 < q ∧ q < 1 ∧ q^(d-1) + 2*q - 2 = 0

theorem unique_root {d : ℕ} (hd : 3 ≤ d) : ∃! q : ℝ, Root d q := by
  let f : ℝ → ℝ := fun t => t^(d-1) + 2*t - 2
  have cont : Continuous f :=
    ((continuous_id.pow _).add (continuous_const.mul continuous_id)).sub continuous_const
  have hf : 0 ∈ Set.Ioo (f 0) (f 1) := by
    have ne : d - 1 ≠ 0 := by omega
    norm_num [Set.mem_Ioo, f, zero_pow ne]
  obtain ⟨q,⟨hq,h1⟩,eq⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn hf
  change q^(d-1) + 2*q - 2 = 0 at eq
  refine ⟨q,⟨hq,h1,eq⟩,?_⟩
  rintro u ⟨hu,_,eu⟩
  rcases le_total u q with h | h
  · linarith only [eq, eu, h, pow_le_pow_left₀ hu.le h (d-1)]
  · linarith only [eq, eu, h, pow_le_pow_left₀ hq.le h (d-1)]

/-- Geometric weights realise the optimum. -/
theorem witness {d : ℕ} {q : ℝ} (h : Root d q) :
    Constraints d (1-q) (fun i => q^i) := by
  obtain ⟨hq,h1,eq⟩ := h
  refine ⟨fun i _ => pow_pos hq i,?_,?_⟩
  · intro i _
    have hi : q^(i+1) ≤ q^i := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_pos hq i).le h1.le
    dsimp only
    rw [max_eq_left hi,pow_succ]
    exact le_of_eq (by ring)
  · dsimp only
    rw [pow_zero,pow_one,max_eq_left (max_le h1.le (pow_le_one₀ hq.le h1.le))]
    linarith only [eq]

-- Compare directly at the endpoint. Any smaller p makes the last
-- inequality strict, even for unnormalised weights and negative p.
private theorem base_step {x y q : ℝ} (hx : 0 < x) (hq : q < 1)
    (h : x-y ≤ (1-q)*max x y) : q*x ≤ y := by
  rcases le_total y x with le | le
  · rw [max_eq_left le] at h
    linarith only [h]
  · exact (mul_le_of_le_one_left hx.le hq.le).trans le

private theorem end_bound {x y z q u : ℝ} (hx : 0 < x) (hq : 0 < q) (h1 : q < 1)
    (hu : u ≤ 1) (eq : u + 2*q - 2 = 0) (hy : q*x ≤ y) (hz : u*x ≤ z) :
    (1-q) * max x (max y z) ≤ -x + y + z := by
  have le : max x (max y z) ≤ x + (y-q*x) + (z-u*x) := by
    refine max_le (by linarith only [hy,hz]) (max_le ?_ ?_)
    · linarith only [hz,mul_le_of_le_one_left hx.le h1.le]
    · linarith only [hy,mul_le_of_le_one_left hx.le hu]
  apply (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr h1.le)).trans
  have e := congrArg (fun a => a*x) eq
  linarith only [e,mul_nonneg hq.le (sub_nonneg.mpr hy),
    mul_nonneg hq.le (sub_nonneg.mpr hz)]

/-- No ordering or normalisation is imposed on the competing weights.
The minimum holds over all real p, hence also in the range 0 < p < 1. -/
theorem least {d : ℕ} {q : ℝ} (hd : 3 ≤ d) (h : Root d q) :
    IsLeast (Feasible d) (1-q) := by
  refine ⟨⟨_,witness h⟩,?_⟩
  rintro p ⟨w,pos,chain,last⟩
  by_contra! lt
  obtain ⟨hq,h1,eq⟩ := h
  have x := pos 0 (by omega)
  have lower (i : ℕ) (hi : i < d) : q^i * w 0 ≤ w i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have li : i < d := by omega
      have m := (pos i li).trans_le (le_max_left (w i) (w (i+1)))
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih li) hq.le).trans
        (base_step (pos i li) h1 ((chain i hi).trans (mul_le_mul_of_nonneg_right lt.le m.le)))
  have y := lower 1 (by omega)
  rw [pow_one] at y
  have lb := end_bound x hq h1 (pow_le_one₀ hq.le h1.le) eq y (lower (d-1) (by omega))
  exact (not_lt_of_ge (lb.trans last)) (mul_lt_mul_of_pos_right lt
    (x.trans_le (le_max_left _ _)))

open Polynomial

/-- Integer polynomial for q. -/
def equation (d : ℕ) : ℤ[X] := X^(d-1) + C 2*X - C 2

private theorem monic_degree {d : ℕ} (hd : 3 ≤ d) :
    (equation d).Monic ∧ (equation d).degree = ↑(d-1 : ℕ) := by
  have a : (C (2:ℤ)*X).degree < (X^(d-1) : ℤ[X]).degree := by
    rw [degree_C_mul_X (by norm_num),degree_X_pow]
    exact_mod_cast (show 1 < d-1 by omega)
  have b : (C (2:ℤ)).degree < (X^(d-1) + C 2*X : ℤ[X]).degree := by
    rw [degree_C (by norm_num),degree_add_eq_left_of_degree_lt a,degree_X_pow]
    exact_mod_cast (show 0 < d-1 by omega)
  exact ⟨((monic_X_pow _).add_of_left a).sub_of_left b,
    (degree_sub_eq_left_of_degree_lt b).trans
      ((degree_add_eq_left_of_degree_lt a).trans (degree_X_pow _))⟩

/-- Eisenstein at the prime 2. -/
theorem irreducible {d : ℕ} (hd : 3 ≤ d) : Irreducible (equation d) := by
  obtain ⟨mon,deg⟩ := monic_degree hd
  have pr := (Ideal.span_singleton_prime Int.prime_two.ne_zero).mpr Int.prime_two
  refine irreducible_of_eisenstein_criterion pr ?_ ?_ ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro i hi
    rw [deg] at hi
    have hi2 : i < d-1 := by exact_mod_cast hi
    have ne := hi2.ne
    rw [Ideal.mem_span_singleton,equation,coeff_sub,coeff_add,coeff_X_pow,
      ite_eq_right ne,zero_add,coeff_C_mul,coeff_C]
    exact dvd_sub (dvd_mul_right _ _) (by split <;> simp)
  · rw [deg]
    exact_mod_cast (show 0 < d-1 by omega)
  · have ne : 0 ≠ d-1 := by omega
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,equation,coeff_sub,coeff_add,
      coeff_X_pow, ite_eq_right ne,coeff_C_mul,coeff_X,coeff_C]
    norm_num

theorem root_minpoly {d : ℕ} {q : ℝ} (hd : 3 ≤ d) (h : Root d q) :
    minpoly ℚ q = (equation d).map (Int.castRingHom ℚ) := by
  have mon := (monic_degree hd).1
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
    (irreducible hd)
  symm
  apply minpoly.eq_of_irreducible_of_monic irr _ (mon.map _)
  change aeval q ((equation d).map (algebraMap ℤ ℚ)) = 0
  rw [aeval_map_algebraMap]
  rw [equation,_root_.map_sub,_root_.map_add,_root_.map_pow,_root_.map_mul,aeval_C,aeval_X]
  simpa using h.2.2

/-- The degree is that of the optimum 1-q itself. -/
theorem optimum_degree {d : ℕ} {q : ℝ} (hd : 3 ≤ d) (h : Root d q) :
    (minpoly ℚ (1-q)).natDegree = d-1 := by
  have eq : 1-q = -q + algebraMap ℚ ℝ 1 := by rw [map_one]; ring
  have unit (n : ℕ) : ((-1 : ℚ[X])^n) = C ((-1 : ℚ)^n) := by simp
  rw [eq,minpoly.add_algebraMap,natDegree_comp,natDegree_X_sub_C,mul_one,
    minpoly.neg,unit,natDegree_C_mul_of_isUnit (isUnit_one.neg.pow _),
    natDegree_comp,natDegree_neg,natDegree_X,mul_one,root_minpoly hd h,
    (monic_degree hd).1.natDegree_map]
  exact natDegree_eq_of_degree_eq_some (monic_degree hd).2

/-- End-to-end result for the reduced feasibility problem in every dimension
at least three, including the degree over the rationals. -/
theorem sharp_family {d : ℕ} (hd : 3 ≤ d) :
    ∃ q : ℝ, Root d q ∧ Constraints d (1-q) (fun i => q^i) ∧
      IsLeast (Feasible d) (1-q) ∧ (minpoly ℚ (1-q)).natDegree = d-1 := by
  obtain ⟨q,h⟩ := (unique_root hd).exists
  exact ⟨q,h,witness h,least hd h,optimum_degree hd h⟩

end Division.Degree
#print axioms Division.Degree.unique_root
#print axioms Division.Degree.least
#print axioms Division.Degree.irreducible
#print axioms Division.Degree.sharp_family
