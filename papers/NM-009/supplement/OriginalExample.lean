import Ornstein

/-! Statement audit of Example 5 (3) on p.354 of
Kazaniecki, Stolyarov and Wojciechowski, Analysis & PDE 10 (2017).
Lean's spatial indices start at 0. The five rows have exactly the order
of the generalized gradient printed there. -/

open MeasureTheory Reduction.Jets
open scoped ContDiff
noncomputable section

namespace OriginalExample
def words : Fin 5 → List (Fin 3) :=
  ![[2,2], [1,1,1,1,1,1], [0,0,0,0], [1,1,1,2], [0,0,2]]
def weights : Fin 3 → ℝ := ![3,2,6]

private theorem pos (k : Fin 3) : 0 < weights k := by
  fin_cases k <;> norm_num [weights]

private theorem same (i : Fin 5) : (∑ k, weights k * (multi (words i) k:ℝ)) = 12 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, weights, multi, words, List.count_cons]

private theorem diff : Function.Injective (fun i => multi (words i)) := by
  intro i j h
  have sep : ∀ u v, multi (words u) 0 = multi (words v) 0 →
      multi (words u) 1 = multi (words v) 1 → u = v := by decide
  exact sep i j (congrFun h 0) (congrFun h 1)

def coord (i : Fin 5) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
def b : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := coord 4 - coord 3
def A : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi fun j => LinearMap.proj ((![2,1,0] : Fin 3 → Fin 5) j)

theorem fails (C : ℝ) (hc : 0 ≤ C) :
    ∃ f : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    C * ((∫ x, |jet [0,0,0,0] f x|) + ((∫ x, |jet [1,1,1,1,1,1] f x|) +
       ∫ x, |jet [2,2] f x|)) < ∫ x, |jet [0,0,2] f x - jet [1,1,1,2] f x| := by
  by_contra! h
  have eqv := Ornstein.real (d:=2) words weights 12 C A b pos (by norm_num) hc same diff
  obtain ⟨c,_,eq⟩ := eqv.mp (by
    intro f hf hs
    simpa [A,b,coord,Ornstein.realArray,words,Fin.sum_univ_succ] using h f hf hs)
  have bad := eq (![0,0,0,0,1] : Fin 5 → ℝ)
  norm_num [A,b,coord,Fin.sum_univ_succ] at bad
end OriginalExample
#check OriginalExample.fails
#print axioms OriginalExample.fails
