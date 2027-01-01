module
public import BlueSkies.CoverageScalesExamples
public import BlueSkies.CoverageScalesUnique

/-! Exact finite-scale theorem for an arbitrary table, with no cyclic
order supplied. The capacity is per observed cell. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d w a M : ℕ} {B : Table R d} {L K : ℝ}

namespace Table

theorem Admits.mono (h : B.Admits L) (hle : L ≤ K) : B.Admits K := by
  obtain ⟨I,inst,μ,z,y,hp⟩ := h
  exact ⟨I,inst,μ,z,y,fun r i => (hp r i).trans hle⟩

theorem fit_reorder (hf : B.Fit) (e : Equiv.Perm (Fin d)) : (B.reorder e).Fit := by
  obtain ⟨z,y,h⟩ := hf
  exact ⟨z,fun i => y (e i),fun r i hi => h r _ ((B.reorder_mem e r i).mp hi)⟩

theorem reorder_id (B : Table R d) : B.reorder (Equiv.refl _) = B := by
  cases B
  simp [reorder]

variable [Fintype R] [NeZero d]

def levelCount (B : Table R d) : ℕ :=
  if hn : Nonempty (Ordering B) then (Classical.choice hn).cycle.levels.card else 0

theorem count_order (P : Ordering B) : B.levelCount = P.cycle.levels.card := by
  have hn : Nonempty (Ordering B) := ⟨P⟩
  rw [levelCount,dite_eq_left hn,(Classical.choice hn).same_levels P]

theorem count_cycle (C : Cycle B) : B.levelCount = C.levels.card := by
  let e := Equiv.refl (Fin d)
  have from_identity_order (A : Table R d) (h : B.reorder e = A) (D : Cycle A) :
      B.levelCount = D.levels.card := by
    subst A
    exact count_order (B:=B) ⟨e,D⟩
  exact from_identity_order B (reorder_id B) C

theorem no_levels_fit (hf : B.Fit) : B.levelCount = 0 := by
  have hn : ¬ Nonempty (Ordering B) := by
    rintro ⟨P⟩
    exact P.cycle.infeasible (fit_reorder hf P.order)
  rw [levelCount,dite_eq_right hn]

theorem no_levels_two (hd : 3 ≤ d) (hc : B.Local) (hw : ∀ r, (B.E r).card ≤ 2) :
    B.levelCount = 0 := by
  by_cases hf : B.Fit
  · exact no_levels_fit hf
  obtain ⟨e,⟨C⟩⟩ := cycle_exists hd hc hf
  rw [count_order (B:=B) ⟨e,C⟩]
  exact C.width_two fun r => by rw [reorder_width]; exact hw r

/-- The guarantee for all tables. The level count is defined directly
from the table and is independent of the order used for extraction. -/
theorem finite_bound (sz : Size d w a) (hc : B.Local) (hw : ∀ r, (B.E r).card ≤ w) :
    B.Admits (rate d w a B.levelCount) := by
  by_cases hf : B.Fit
  · exact fit_admits hf (div_pos (T_pos sz.lower) (D_pos sz _)).le
  obtain ⟨e,⟨C⟩⟩ := cycle_exists sz.dim hc hf
  rw [count_order (B:=B) ⟨e,C⟩]
  exact B.unorder e (C.guarantee sz fun r => by rw [reorder_width]; exact hw r)

theorem two_bound (hd : 3 ≤ d) (hc : B.Local) (hw : ∀ r, (B.E r).card ≤ 2) :
    B.Admits (1/(2*(d:ℝ))) := by
  have h := finite_bound (full_size hd) hc (full_width B)
  rwa [no_levels_two hd hc hw,zero_rate] at h

end Table

variable [NeZero d]

def Capacity (d w M : ℕ) [NeZero d] (L : ℝ) :=
  ∀ (R : Type) [Fintype R] (B : Table R d), B.Local →
    (∀ r, (B.E r).card ≤ w) → B.levelCount = M → B.Admits L

/-- Least simultaneous miss bound for all locally compatible finite
tables of the specified width and scale count. -/
theorem finite_optimum (sz : Size d w a) (M : ℕ) :
    IsLeast {L | Capacity d w M L} (rate d w a M) := by
  constructor
  · intro R inst B hc hw hm
    rw [← hm]
    exact Table.finite_bound sz hc hw
  · intro L h
    obtain ⟨B,C,hc,_,_,hw,hm,hopt⟩ := sharp_tables sz M
    exact hopt.2 (h _ B hc hw ((Table.count_cycle C).trans hm))

theorem two_optimum (hd : 3 ≤ d) :
    IsLeast {L | Capacity d 2 0 L} (1/(2*(d:ℝ))) := by
  constructor
  · exact fun _ _ _ hc hw _ => Table.two_bound hd hc hw
  · intro L h
    obtain ⟨B,hc,_,_,hw,hopt⟩ := sharp_two hd
    have w (r) := (hw r).le
    exact hopt.2 (h _ B hc w (Table.no_levels_two hd hc w))

end BlueSkies.CoverageScales
