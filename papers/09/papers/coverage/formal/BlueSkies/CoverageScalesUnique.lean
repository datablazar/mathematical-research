module
public import BlueSkies.CoverageScalesOrder

/-! The positive cyclic order is unique up to rotation. In particular
the number of levels is an invariant of the table in its original order. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d] {B : Table R d}

structure Ordering (B : Table R d) where
  order : Equiv.Perm (Fin d)
  cycle : Cycle (B.reorder order)

namespace Ordering
variable (P Q : Ordering B)

/-- Coordinates in Q written in the order of P. -/
def relabel : Equiv.Perm (Fin d) := Q.order.trans P.order.symm

theorem back (j : Fin d) : P.order (P.relabel Q j) = Q.order j := by simp [relabel]

theorem cell (r : R) (j : Fin d) :
    P.relabel Q j ∈ (B.reorder P.order).E r ↔ j ∈ (B.reorder Q.order).E r := by
  rw [Table.reorder_mem,Table.reorder_mem,back]

/-- Deficit eᵢ in order P satisfies every bound except, possibly, the
one directed arc i → i+1. Hence Q must include that arc. -/
theorem uses (i : Fin d) :
    ∃ j, P.relabel Q j = i ∧ P.relabel Q (j+1) = i+1 := by
  by_contra! bad
  obtain ⟨y,hy⟩ := P.cycle.draw_exists (vertex_mem i)
  let Y (j : Fin d) := y (P.relabel Q j)
  have ok (j : Fin d) : Q.cycle.L j ≤ diff Y j := by
    obtain ⟨r,hj,w⟩ := Q.cycle.attained j
    obtain ⟨ha,hb⟩ := ((B.reorder Q.order).edges_iff r j).mp hj
    have safe (e : P.relabel Q (j+1) = P.relabel Q j + 1) :
        vertex i (P.relabel Q j) ≤ P.cycle.slack r (P.relabel Q j) := by
      have ne : P.relabel Q j ≠ i := by
        intro eq
        rw [eq] at e
        exact bad j eq e
      rw [vertex,ite_eq_right ne.symm]
      exact P.cycle.nonneg r _ (((B.reorder P.order).edges_iff r _).mpr
        ⟨(P.cell Q r j).mpr ha,e ▸ (P.cell Q r _).mpr hb⟩)
    have h := P.cycle.overlap (vertex_mem i) hy r _ _
      ((P.cell Q r _).mpr ha) ((P.cell Q r _).mpr hb) safe
    change B.l r (P.order (P.relabel Q j)) + Y j ≤
      B.u r (P.order (P.relabel Q (j+1))) + Y (j+1) at h
    rw [back,back] at h
    rw [← w]
    change B.l r (Q.order j) - B.u r (Q.order (j+1)) ≤ Y (j+1) - Y j
    linarith
  exact Q.cycle.pos.not_ge ((sum_le_sum (fun j _ => ok j)).trans_eq (sum_diff Y))

theorem rotation (j : Fin d) : P.relabel Q (j+1) = P.relabel Q j + 1 := by
  obtain ⟨k,hk,e⟩ := P.uses Q (P.relabel Q j)
  rwa [(P.relabel Q).injective hk] at e

theorem edges (r : R) (j : Fin d) :
    P.relabel Q j ∈ (B.reorder P.order).edges r ↔ j ∈ (B.reorder Q.order).edges r := by
  rw [Table.edges_iff,Table.edges_iff,← rotation,cell,cell]

theorem weight (r : R) (j : Fin d) :
    (B.reorder P.order).weight r (P.relabel Q j) = (B.reorder Q.order).weight r j := by
  change B.l r (P.order (P.relabel Q j)) - B.u r (P.order (P.relabel Q j + 1)) =
    B.l r (Q.order j) - B.u r (Q.order (j+1))
  rw [← rotation,back,back]

theorem bound (j : Fin d) : P.cycle.L (P.relabel Q j) = Q.cycle.L j := by
  apply le_antisymm
  · obtain ⟨r,hr,h⟩ := P.cycle.attained (P.relabel Q j)
    rw [← h,weight]
    exact Q.cycle.bound r _ ((P.edges Q r j).mp hr)
  · obtain ⟨r,hr,h⟩ := Q.cycle.attained j
    rw [← h,← weight P Q]
    exact P.cycle.bound r _ ((P.edges Q r j).mpr hr)

theorem total : P.cycle.total = Q.cycle.total := by
  unfold Cycle.total
  rw [← Equiv.sum_comp (P.relabel Q) P.cycle.L]
  exact sum_congr rfl fun j _ => P.bound Q j

theorem slack (r : R) (j : Fin d) :
    P.cycle.slack r (P.relabel Q j) = Q.cycle.slack r j := by
  rw [Cycle.slack,Cycle.slack,bound,weight,total]

theorem level {r : R} {t : ℝ} (h : Q.cycle.IsLevel r t) : P.cycle.IsLevel r t := by
  have eq : ((B.reorder Q.order).edges r).image (P.relabel Q) =
      (B.reorder P.order).edges r := by
    ext i
    obtain ⟨j,rfl⟩ := (P.relabel Q).surjective i
    rw [mem_image,P.edges Q]
    exact ⟨fun ⟨k,hk,e⟩ => (P.relabel Q).injective e ▸ hk,fun hj => ⟨j,hj,rfl⟩⟩
  refine ⟨?_,h.2.1,h.2.2.1,?_,?_⟩
  · rw [← eq,card_image_of_injective _ (P.relabel Q).injective]
    exact h.1
  · intro i hi
    obtain ⟨j,rfl⟩ := (P.relabel Q).surjective i
    rw [slack]
    exact h.2.2.2.1 j ((P.edges Q r j).mp hi)
  · rcases h.2.2.2.2 with e|⟨j,hj,h⟩
    · exact .inl e
    · exact .inr ⟨_,(P.edges Q r j).mpr hj,h.trans (P.slack Q r j).symm⟩

theorem same_levels [Fintype R] : P.cycle.levels = Q.cycle.levels := by
  ext t
  rw [Cycle.mem_levels,Cycle.mem_levels]
  exact ⟨fun ⟨r,h⟩ => ⟨r,Q.level P h⟩,fun ⟨r,h⟩ => ⟨r,P.level Q h⟩⟩

end Ordering
end BlueSkies.CoverageScales
