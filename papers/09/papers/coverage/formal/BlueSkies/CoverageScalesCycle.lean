module
public import BlueSkies.CoverageScalesTable

/-! Work in the cyclic order of an obstructing Hamiltonian cycle.
Retain the total weight as a scaling factor, so endpoints need no rescaling. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d]

def diff (y : Fin d → ℝ) (i : Fin d) := y (i+1) - y i

theorem shift_sum (y : Fin d → ℝ) : (∑ i, y (i+1)) = ∑ i, y i :=
  Equiv.sum_comp (Equiv.addRight (1 : Fin d)) y

theorem sum_diff (y : Fin d → ℝ) : (∑ i, diff y i) = 0 := by
  simp only [diff,sum_sub_distrib,shift_sum,sub_self]

open scoped Fin.NatCast in
theorem integrate (hd : 3 ≤ d) {v : Fin d → ℝ} (hv : (∑ i, v i) = 0) :
    ∃ y, ∀ i, diff y i = v i := by
  let g (k : ℕ) := v (k : Fin d)
  let S (n : ℕ) := ∑ k ∈ range n, g k
  have zero : S d = 0 := by
    unfold S
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [g] using hv
  refine ⟨fun i => S i.val,fun i => ?_⟩
  have e : S (i+1).val = S (i.val+1) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < d by omega)]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt i.isLt) with h|h
    · rw [Nat.mod_eq_of_lt h]
    · change i.val + 1 = d at h
      rw [h,Nat.mod_self,zero]
      simp [S]
  rw [diff,e]
  simp [S,sum_range_succ,g]

/-- A function nondecreasing away from the two edges incident to c
attains its maximum off c just before c. -/
theorem cut_max (z : Fin d → ℝ) (i : Fin d)
    (hm : ∀ k, k ≠ i → k ≠ i+1 → z k ≤ z (k+1)) (j : Fin d) (hj : j ≠ i+1) :
    z j ≤ z i := by
  by_contra! h
  let S := univ.filter fun k => k ≠ i+1 ∧ z i < z k
  have e : S = univ := by
    apply closed_cycle (A:=S) ⟨j,mem_filter.mpr ⟨mem_univ _,hj,h⟩⟩
    intro k hk
    obtain ⟨hne,hlt⟩ := (mem_filter.mp hk).2
    have ne : k ≠ i := fun eq => hlt.ne (congrArg z eq.symm)
    exact mem_filter.mpr ⟨mem_univ _,fun eq => ne (add_right_cancel eq),hlt.trans_le (hm k ne hne)⟩
  have hi : i ∈ S := e.symm ▸ mem_univ i
  exact (lt_irrefl _) (mem_filter.mp hi).2.2

namespace Table

def edges (B : Table R d) (r : R) :=
  univ.filter fun i => i ∈ B.E r ∧ i+1 ∈ B.E r

def weight (B : Table R d) (r : R) (i : Fin d) := B.l r i - B.u r (i+1)

theorem edges_iff (B : Table R d) (r : R) (i : Fin d) :
    i ∈ B.edges r ↔ i ∈ B.E r ∧ i+1 ∈ B.E r := by simp [edges]

theorem boundary_sub (B : Table R d) (r : R) : boundary (B.edges r) ⊆ B.E r := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact ((B.edges_iff r i).mp hi).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ((B.edges_iff r j).mp hj).2

theorem weight_le {B : Table R d} {r : R} {i : Fin d} {z : ℝ} {y : Fin d → ℝ}
    (h : B.inside r i z y) (g : B.inside r (i+1) z y) : B.weight r i ≤ diff y i := by
  unfold weight diff
  linarith [h.1,g.2]

end Table

structure Cycle (B : Table R d) where
  dim : 3 ≤ d
  compat : B.Local
  L : Fin d → ℝ
  pos : 0 < ∑ i, L i
  bound : ∀ r i, i ∈ B.edges r → B.weight r i ≤ L i
  attained : ∀ i, ∃ r, i ∈ B.edges r ∧ B.weight r i = L i

namespace Cycle
variable {B : Table R d} (C : Cycle B)

def total := ∑ i, C.L i

def slack (r : R) (i : Fin d) := (C.L i - B.weight r i) / C.total

def Draws (x y : Fin d → ℝ) : Prop := ∀ i, diff y i = C.L i - C.total*x i

theorem nonneg (r : R) (i : Fin d) (hi : i ∈ B.edges r) : 0 ≤ C.slack r i :=
  div_nonneg (sub_nonneg.mpr (C.bound r i hi)) C.pos.le

theorem anchor (i : Fin d) : ∃ r, i ∈ B.edges r ∧ C.slack r i = 0 := by
  obtain ⟨r,hi,e⟩ := C.attained i
  exact ⟨r,hi,by simp [slack,e]⟩

include C in
theorem exists_row : Nonempty R := by
  obtain ⟨r,_⟩ := C.attained 0
  exact ⟨r⟩

include C in
theorem infeasible : ¬ B.Fit := by
  rintro ⟨z,y,h⟩
  have hi (i : Fin d) : C.L i ≤ diff y i := by
    obtain ⟨r,hr,e⟩ := C.attained i
    obtain ⟨ha,hb⟩ := (B.edges_iff r i).mp hr
    rw [← e]
    exact Table.weight_le (h r i ha) (h r (i+1) hb)
  exact C.pos.not_ge ((sum_le_sum fun i _ => hi i).trans_eq (sum_diff y))

theorem draw_exists {x : Fin d → ℝ} (hx : x ∈ simplex (Fin d)) : ∃ y, C.Draws x y := by
  apply integrate C.dim (v:=fun i => C.L i - C.total*x i)
  rw [sum_sub_distrib,← mul_sum,hx.2,mul_one,total,sub_self]

variable {x y : Fin d → ℝ}

/-- Delete the successor of i. The difference between a deletion fit
and the proposed column vector is monotone along the remaining path. -/
theorem off_edge (hx : x ∈ simplex (Fin d)) (hy : C.Draws x y)
    (r : R) (i j : Fin d) (hi : i ∈ B.E r) (hj : j ∈ B.E r) (he : j ≠ i+1) :
    B.l r i + y i ≤ B.u r j + y j := by
  obtain ⟨z,Y,h⟩ := C.compat (i+1)
  have hm (k : Fin d) (hk : k ≠ i) (hne : k ≠ i+1) :
      Y k - y k ≤ Y (k+1) - y (k+1) := by
    obtain ⟨s,hs,es⟩ := C.attained k
    obtain ⟨ha,hb⟩ := (B.edges_iff s k).mp hs
    have hbnd := Table.weight_le (h s k ha hne)
      (h s (k+1) hb (fun eq => hk (add_right_cancel eq)))
    have hle : diff y k ≤ diff Y k :=
      (hy k).le.trans ((sub_le_self _ (mul_nonneg C.pos.le (hx.1 k))).trans (es.ge.trans hbnd))
    unfold diff at hle
    linarith
  have hcut := cut_max (fun k => Y k - y k) i hm j he
  have lo := (h r i hi (succ_ne C.dim i).symm).1
  have up := (h r j hj he).2
  linarith

theorem overlap (hx : x ∈ simplex (Fin d)) (hy : C.Draws x y)
    (r : R) (i j : Fin d) (hi : i ∈ B.E r) (hj : j ∈ B.E r)
    (ok : j = i+1 → x i ≤ C.slack r i) : B.l r i + y i ≤ B.u r j + y j := by
  by_cases he : j = i+1
  · subst j
    have hs := (le_div_iff₀ (show 0 < C.total from C.pos)).mp (ok rfl)
    have e := hy i
    unfold Table.weight at hs
    unfold diff at e
    linarith
  exact C.off_edge hx hy r i j hi hj he

end Cycle
end BlueSkies.CoverageScales
