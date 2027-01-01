module
public import BlueSkies.CoverageNextAlternating

/-! Local precedence at the endpoints of an ordered triple. Every position
ranks its outgoing triples first and its incoming triples in reverse order. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin
variable {J : Type} [Fintype J] {d r : ℕ} {c a : J → Fin d} {v : J → ℝ}

structure Frame [NeZero d] (c a : J → Fin d) : Prop where
  distinct : ∀ j, c j ≠ a j
  adj : ∀ j, c j + 1 = a j ∨ a j + 1 = c j

def star (c a : J → Fin d) (i : Fin d) := univ.filter fun j => c j = i ∨ a j = i

namespace Frame
variable [NeZero d] (e : Frame c a)
include e

omit [NeZero d] e in
theorem ends (j : J) (i : Fin d) : j ∈ star c a i ↔ c j=i ∨ a j=i := by simp [star]

theorem card (i : Fin d) : (star c a i).card = deg c a i := by
  unfold deg count star
  have dis : Disjoint (univ.filter fun j => c j=i) (univ.filter fun j => a j=i) := by
    rw [disjoint_left]
    exact fun j h g => e.distinct j ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)
  rw [←card_union_of_disjoint dis,filter_or]

omit [NeZero d] e in
theorem adj_pair (j : J) {i k : Fin d} (hi : j ∈ star c a i) (hk : j ∈ star c a k)
    (ne : i ≠ k) : (c j=i ∧ a j=k) ∨ (c j=k ∧ a j=i) := by
  rcases (ends _ _).mp hi with x|x <;> rcases (ends _ _).mp hk with y|y
  · exact (ne (x.symm.trans y)).elim
  · exact .inl ⟨x,y⟩
  · exact .inr ⟨y,x⟩
  exact (ne (x.symm.trans y)).elim

omit [NeZero d] e in
theorem eq_other (j : J) {i k l : Fin d} (hi : j ∈ star c a i) (hk : j ∈ star c a k)
    (hl : j ∈ star c a l) (ne : i ≠ k) (ne' : i ≠ l) : k = l := by
  rcases adj_pair _ hi hk ne with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases adj_pair _ hi hl ne' with ⟨x,y⟩|⟨x,y⟩
  · exact b.symm.trans y
  · exact (ne (y.symm.trans b)).elim
  · exact (ne (x.symm.trans a)).elim
  exact a.symm.trans x

theorem local_sum (v : J → ℝ) (i : Fin d) :
    ∑ j ∈ star c a i, v j = D c a v i := by
  rw [star,sum_filter,D,wt,wt,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : c j=i
  · simp [sel,h,show a j ≠ i from fun g => e.distinct j (h.trans g.symm)]
  simp [sel,h]

theorem local_error (v : J → ℝ) (i : Fin d) :
    deficit c a v i = ((∑ j ∈ star c a i, v j)-f (deg c a i))^2 +
      ∑ j ∈ star c a i, (v j-unitPrice (deg c a i))^2 := by
  rw [e.local_sum,star,sum_filter,deficit,add_assoc,err,err,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : c j=i
  · simp [h,show a j ≠ i from fun g => e.distinct j (h.trans g.symm)]
  simp [h]

end Frame

variable [LinearOrder J]

def prior (c a : J → Fin d) (i : Fin d) (j k : J) :=
  (c j=i ∧ a k=i) ∨ (c j=i ∧ c k=i ∧ j<k) ∨ (a j=i ∧ a k=i ∧ k<j)

def prefixMass (c a : J → Fin d) (v : J → ℝ) (i : Fin d) (k : J) :=
  ∑ j ∈ star c a i, if prior c a i j k then v j else 0

namespace Frame
variable [NeZero d] (e : Frame c a)
include e

omit [Fintype J] in
theorem irref (i : Fin d) (j : J) : ¬ prior c a i j j := by
  simp [prior]
  exact fun x y => e.distinct j (x.trans y.symm)

theorem reverse {i : Fin d} {j k : J} (hj : j ∈ star c a i) (hk : k ∈ star c a i)
    (ne : j ≠ k) : prior c a i k j ↔ ¬ prior c a i j k := by
  have diff {j : J} (h : c j = i) : a j ≠ i := fun g => e.distinct _ (h.trans g.symm)
  have diff' {j : J} (h : a j = i) : c j ≠ i := fun g => e.distinct _ (g.trans h.symm)
  rcases (ends _ _).mp hj with x|x
  · rcases (ends _ _).mp hk with y|y
    · simp [prior,x,y,diff x,diff y,le_iff_lt_or_eq,ne.symm]
    simp [prior,x,y,diff x,diff' y]
  rcases (ends _ _).mp hk with y|y
  · simp [prior,x,y,diff' x,diff y]
  simp [prior,x,y,diff' x,diff' y,le_iff_lt_or_eq,ne]

omit [Fintype J] in
theorem split_entry (j k : J) :
    entry c a j k = (if j = k then 2 else 0) +
      (if prior c a (c j) k j then 1 else 0) +
      (if prior c a (a j) k j then 1 else 0) := by
  have h : prior c a (c j) k j ↔ c k = c j ∧ k<j := by
    simp [prior,(e.distinct j).symm]
  have h' : prior c a (a j) k j ↔ c k = a j ∨ (a k = a j ∧ j<k) := by
    simp [prior,e.distinct j]
  rw [h,h']
  rcases lt_trichotomy j k with hj|hj|hj
  · simp only [entry,hj.ne,hj.le,hj.not_ge,not_lt.mpr hj.le,hj,↓reduceIte]
    by_cases t : c k = a j
    · simp [t,show a k ≠ a j from fun g => e.distinct k (t.trans g.symm)]
    simp [t]
  · subst k
    simp [entry,e.distinct j]; norm_num
  simp [entry,hj.ne.symm,hj.le,hj.not_ge,not_lt.mpr hj.le,hj,add_comm]

omit e [NeZero d] in
theorem to_sum (i : Fin d) (v : J → ℝ) (j : J) :
    prefixMass c a v i j = ∑ k, (if prior c a i k j then 1 else 0) * v k := by
  rw [prefixMass,star,sum_filter]
  apply sum_congr rfl
  intro k _
  by_cases h : c k=i ∨ a k=i
  · simp [h,ite_mul]
  simp [prior,(not_or.mp h).1,(not_or.mp h).2]

theorem row (v : J → ℝ) (j : J) :
    mul (entry c a) v j = 2*v j + prefixMass c a v (c j) j + prefixMass c a v (a j) j := by
  simp only [mul,e.split_entry,add_mul,sum_add_distrib,to_sum]
  simp [ite_mul]

theorem half (sol : Solves (entry c a) v) (j : J) : v j ≤ 1/2 := by
  rcases (sol j).1.eq_or_lt with h|h
  · linarith
  have eq := (sol j).2.2 h
  rw [e.row] at eq
  have nn (i : Fin d) : 0 ≤ prefixMass c a v i j :=
    sum_nonneg fun k _ => by split; exact (sol k).1; exact le_rfl
  linarith [nn (c j),nn (a j)]

theorem total (v : J → ℝ) :
    ∑ j, mul (entry c a) v j = 2*(∑ j, v j) + ∑ i, ∑ j, prefixMass c a v i j := by
  have local_eq (j : J) :
      ∑ i, prefixMass c a v i j = prefixMass c a v (c j) j + prefixMass c a v (a j) j := by
    rw [←sum_pair (f:=fun i => prefixMass c a v i j) (e.distinct j)]
    refine (sum_subset (subset_univ _) ?_).symm
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    simp [prefixMass,prior,Ne.symm hi.1,Ne.symm hi.2]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => prefixMass c a v i j)]
  simp only [e.row,local_eq,sum_add_distrib,mul_sum,add_assoc]

end Frame
end Thin

end BlueSkies.CoverageScales.Triples
