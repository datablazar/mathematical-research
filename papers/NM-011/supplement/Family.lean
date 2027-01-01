import First
import Degree

/-! Section 5. The sharp family written as actual differences of monomial
exponents. Dimensions at least three are indexed as n+3, with coordinates
from 0 to n+2. The order of those coordinates is the original order.
The equivalence below is for the maximum over the support, for any p. -/
open Finset
noncomputable section
namespace Division.Degree

/-- The chain row i is eᵢ−eᵢ₊₁. The extra row is −e₀+e₁+e_last. -/
def family (n : ℕ) : Option (Fin (n+2)) → Fin (n+3) → ℤ
  | some i, j => if j = i.castSucc then 1 else if j = i.succ then -1 else 0
  | none, j => if j = 0 then -1 else if j = 1 ∨ j = Fin.last (n+2) then 1 else 0

theorem family_neg (n : ℕ) (k : Option (Fin (n+2))) : ∃ j, family n k j < 0 := by
  cases k with
  | none => exact ⟨0, by simp [family]⟩
  | some i =>
    have h : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
    exact ⟨i.succ, by simp [family,h]⟩

theorem family_ne (n : ℕ) (k : Option (Fin (n+2))) : ∃ j, family n k j ≠ 0 := by
  obtain ⟨j,hj⟩ := family_neg n k
  exact ⟨j,hj.ne⟩

theorem family_bounds (n : ℕ) (k : Option (Fin (n+2))) (j : Fin (n+3)) :
    -1 ≤ family n k j ∧ family n k j ≤ 1 := by
  cases k <;> simp only [family] <;> split_ifs <;> norm_num

/-- For the target with exponent one in every coordinate. -/
def generator (n : ℕ) (k : Option (Fin (n+2))) (j : Fin (n+3)) : ℕ :=
  (1 - family n k j).toNat

theorem generator_difference (n : ℕ) (k : Option (Fin (n+2))) (j : Fin (n+3)) :
    (1 : ℤ) - (generator n k j : ℤ) = family n k j := by
  have h := family_bounds n k j
  unfold generator
  omega

theorem generator_bound (n : ℕ) (k : Option (Fin (n+2))) (j : Fin (n+3)) :
    generator n k j ≤ 2 := by
  have h := family_bounds n k j
  unfold generator
  omega

theorem no_divisor (n : ℕ) (k : Option (Fin (n+2))) : ¬ ∀ j, generator n k j ≤ 1 := by
  obtain ⟨j,hj⟩ := family_neg n k
  have h := generator_difference n k j
  intro div
  specialize div j
  omega

private theorem sum_support {d : ℕ} (a : Fin d → ℤ) (w : Fin d → ℝ) :
    First.weighted a w = ∑ j ∈ First.support a, (a j : ℝ)*w j := by
  symm
  apply sum_subset (subset_univ _)
  intro j _ out
  have h : a j = 0 := by simpa [First.support] using out
  simp [h]

variable {n : ℕ}

theorem chain_support (i : Fin (n+2)) :
    First.support (family n (some i)) = {i.castSucc,i.succ} := by
  ext j
  rw [First.support,Finset.mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,family]
  split_ifs <;> simp_all

theorem last_support (n : ℕ) :
    First.support (family n none) = {0,1,Fin.last (n+2)} := by
  ext j
  rw [First.support,Finset.mem_filter]
  simp only [mem_univ,true_and,mem_insert,mem_singleton,family]
  split_ifs <;> simp_all

private theorem chain_row (p : ℝ) (w : Fin (n+3) → ℝ) (i : Fin (n+2)) :
    First.weighted (family n (some i)) w ≤
        p * (First.support (family n (some i))).sup' (First.nonempty (family_ne n (some i))) w ↔
      w i.castSucc - w i.succ ≤ p * max (w i.castSucc) (w i.succ) := by
  have h : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have mx := sup'_congr (First.nonempty (family_ne n (some i)))
    (f := w) (g := w) (chain_support i) (fun _ _ => rfl)
  rw [mx, sup'_insert (singleton_nonempty _), sup'_singleton, sum_support, chain_support i,
    sum_insert (by simpa using h), sum_singleton]
  simp [family,h.symm,sub_eq_add_neg]

private theorem last_row (p : ℝ) (w : Fin (n+3) → ℝ) :
    First.weighted (family n none) w ≤
        p * (First.support (family n none)).sup' (First.nonempty (family_ne n none)) w ↔
      -w 0 + w 1 + w (Fin.last (n+2)) ≤ p * max (w 0) (max (w 1) (w (Fin.last (n+2)))) := by
  have hz : (0 : Fin (n+3)) ≠ 1 := by
    intro h
    have e := congrArg Fin.val h
    simp only [Fin.val_zero,Fin.val_one] at e
    omega
  have hl : (0 : Fin (n+3)) ≠ Fin.last (n+2) := by
    intro h
    have e := congrArg Fin.val h
    simp only [Fin.val_zero,Fin.val_last] at e
    omega
  have ho : (1 : Fin (n+3)) ≠ Fin.last (n+2) := by
    intro h
    have e := congrArg Fin.val h
    simp only [Fin.val_one,Fin.val_last] at e
    omega
  have mx := sup'_congr (First.nonempty (family_ne n none))
    (f := w) (g := w) (last_support n) (fun _ _ => rfl)
  rw [mx, sup'_insert (insert_nonempty _ _), sup'_insert (singleton_nonempty _),
    sup'_singleton, sum_support, last_support,
    sum_insert (by simp [hz,hl]), sum_insert (by simpa using ho), sum_singleton]
  simp [family,hz.symm,hl.symm,add_assoc]

private theorem constraints_iff (n : ℕ) (p : ℝ) (w : ℕ → ℝ) :
    ((∀ j : Fin (n+3), 0 < w j.val) ∧
      ∀ k, First.weighted (family n k) (fun j => w j.val) ≤
        p * (First.support (family n k)).sup' (First.nonempty (family_ne n k))
          (fun j => w j.val)) ↔ Constraints (n+3) p w := by
  constructor
  · rintro ⟨pos,rows⟩
    refine ⟨fun j hj => pos ⟨j,hj⟩,?_,?_⟩
    · intro j hj
      let i : Fin (n+2) := ⟨j,by omega⟩
      exact (chain_row p (fun k => w k.val) i).mp (rows (some i))
    exact (last_row p (fun k : Fin (n+3) => w k.val)).mp (rows none)
  rintro ⟨pos,chain,last⟩
  refine ⟨fun j => pos j j.isLt,?_⟩
  rintro (_|i)
  · exact (last_row p _).mpr last
  exact (chain_row p _ i).mpr (chain i.val (by omega))

/-- The support-max inequalities of these actual monomial differences
are precisely the constraints used in the degree calculation. -/
theorem family_iff (n : ℕ) (p : ℝ) :
    (∃ w : Fin (n+3) → ℝ, (∀ j, 0 < w j) ∧
      ∀ k, First.weighted (family n k) w ≤
        p * (First.support (family n k)).sup' (First.nonempty (family_ne n k)) w) ↔
    p ∈ Feasible (n+3) := by
  constructor
  · rintro ⟨w,hw,h⟩
    let z (i : ℕ) := if hi : i < n+3 then w ⟨i,hi⟩ else 0
    have e : (fun j : Fin (n+3) => z j.val) = w := by
      funext j
      simp [z,j.isLt]
    refine ⟨z,(constraints_iff n p z).mp ⟨?_,?_⟩⟩
    · intro j
      simpa [z,j.isLt] using hw j
    rw [e]
    exact h
  rintro ⟨z,h⟩
  exact ⟨(fun j => z j.val),(constraints_iff n p z).mpr h⟩

/-- The generators x³ and y⁴ in dimension two. -/
def pair_generator : Bool → Fin 2 → ℕ
  | false, j => if j = 0 then 3 else 0
  | true, j => if j = 0 then 0 else 4

/-- Their differences from the target x²y², namely (−1,2) and (2,−2). -/
def pair (k : Bool) (j : Fin 2) : ℤ := 2 - (pair_generator k j : ℤ)

theorem pair_neg (k : Bool) : ∃ j, pair k j < 0 := by
  cases k with
  | false => exact ⟨0,by norm_num [pair,pair_generator]⟩
  | true => exact ⟨1,by norm_num [pair,pair_generator]⟩

theorem pair_ne (k : Bool) : ∃ j, pair k j ≠ 0 := by
  obtain ⟨j,hj⟩ := pair_neg k
  exact ⟨j,hj.ne⟩

theorem pair_no_divisor (k : Bool) : ¬ ∀ j, pair_generator k j ≤ 2 := by
  obtain ⟨j,hj⟩ := pair_neg k
  unfold pair at hj
  intro div
  specialize div j
  omega

theorem pair_support (k : Bool) : First.support (pair k) = {0,1} := by
  ext j
  rw [First.support,Finset.mem_filter]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> cases k <;> norm_num [pair,pair_generator]

private theorem pair_rows (p : ℝ) (w : Fin 2 → ℝ) :
    (∀ k, First.weighted (pair k) w ≤
        p * (First.support (pair k)).sup' (First.nonempty (pair_ne k)) w) ↔
      (-w 0 + 2 * w 1 ≤ p * max (w 0) (w 1)) ∧
      (2 * w 0 - 2 * w 1 ≤ p * max (w 0) (w 1)) := by
  have mx (k : Bool) :
      (First.support (pair k)).sup' (First.nonempty (pair_ne k)) w = max (w 0) (w 1) := by
    have e := sup'_congr (First.nonempty (pair_ne k))
      (f := w) (g := w) (pair_support k) (fun _ _ => rfl)
    rw [e,sup'_insert (singleton_nonempty _),sup'_singleton]
  simp only [mx,First.weighted,Fin.sum_univ_two,Bool.forall_bool]
  norm_num [pair,pair_generator,sub_eq_add_neg]

/-- The exact minimum occurs at weight ratio w₁/w₀ = 3/4. -/
theorem pair_least :
    IsLeast {p : ℝ | ∃ w : Fin 2 → ℝ, (∀ j, 0 < w j) ∧
      ∀ k, First.weighted (pair k) w ≤
        p * (First.support (pair k)).sup' (First.nonempty (pair_ne k)) w} (1/2) := by
  refine ⟨⟨fun j => if j = 0 then 4 else 3,?_,(pair_rows _ _).mpr ?_⟩,?_⟩
  · intro j
    dsimp only
    split <;> norm_num
  · norm_num
  rintro p ⟨w,pos,h⟩
  obtain ⟨hu,hv⟩ := (pair_rows p w).mp h
  apply (mul_le_mul_iff_of_pos_right ((pos 0).trans_le (le_max_left (w 0) (w 1)))).mp
  rcases le_total (w 0) (w 1) with le | le
  · rw [max_eq_right le] at hu ⊢
    linarith only [hu,le,pos 1]
  rw [max_eq_left le] at hu hv ⊢
  linarith only [hu,hv]

theorem pair_optimal_ratio (w : Fin 2 → ℝ) (pos : ∀ j, 0 < w j)
    (h : ∀ k, First.weighted (pair k) w ≤
      (1/2) * (First.support (pair k)).sup' (First.nonempty (pair_ne k)) w) :
    w 1 / w 0 = 3/4 := by
  obtain ⟨hu,hv⟩ := (pair_rows _ w).mp h
  apply (div_eq_iff (pos 0).ne').mpr
  rcases le_total (w 0) (w 1) with le | le
  · rw [max_eq_right le] at hu
    linarith only [hu,le,pos 1]
  rw [max_eq_left le] at hu hv
  linarith only [hu,hv]

theorem pair_degree : (minpoly ℚ (1/2 : ℝ)).natDegree = 1 := by
  have eq : (1/2 : ℝ) = algebraMap ℚ ℝ (1/2) := by norm_num
  rw [eq,minpoly.eq_X_sub_C,Polynomial.natDegree_X_sub_C]

end Division.Degree
