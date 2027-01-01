module

public import Spectrum
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Boundary cases for recovery

The examples include rank zero, coincident and orthogonal directions, and
a repeated interior cosine. The last two pairs isolate the roles of the
known rank and the nonnegative branch in the polynomial inversion.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw
open Polynomial

theorem recover_empty : ([] : List ℝ).Perm [] :=
  recover (by simp [Valid]) (by simp [Valid]) rfl rfl

theorem recover_all_unit : (reflect 3 (spectrum [1,1,1])).roots.map (fun r => Real.sqrt (r + 1)) =
    (([1,1,1] : List ℝ) : Multiset ℝ) :=
  spectrum_inverse (c := [1,1,1]) (by simp [Valid, Set.mem_Icc])

theorem recover_all_zero : (reflect 2 (spectrum [0,0])).roots.map (fun r => Real.sqrt (r + 1)) =
    (([0,0] : List ℝ) : Multiset ℝ) :=
  spectrum_inverse (c := [0,0]) (by simp [Valid, Set.mem_Icc])

theorem recover_repeated : ([1,0,1/2,1/2] : List ℝ).Perm [1/2,0,1/2,1] := by
  refine recover ?_ ?_ rfl ?_
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num [Set.mem_Icc]
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> norm_num [Set.mem_Icc]
  · simp only [spectrum_cons, spectrum_nil]
    ring

-- Omitting the rank would make inversion false.
theorem rank_needed : spectrum [1] = spectrum [] ∧ ¬ ([1] : List ℝ).Perm [] := by simp [spectrum]

-- Allowing negative cosines would also make inversion false.
theorem nonneg_needed : spectrum [1] = spectrum [-1] ∧ ¬ ([1] : List ℝ).Perm [-1] := by
  norm_num [spectrum, List.perm_singleton]

end CalendarLaw
