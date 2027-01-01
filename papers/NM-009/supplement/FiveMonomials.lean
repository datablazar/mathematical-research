import Ornstein

/-! Comparison with the hypotheses of Kazaniecki and Wojciechowski,
Theorems 2.1 and 2.3. The five multi-indices (8-2j,j) have weighted
degree 8. The target has j=2. The direct hypothesis checks are in
Comparisons.wls. Here we test the real whole-space comparison itself. -/

open MeasureTheory Reduction.Jets
open scoped ContDiff
noncomputable section

namespace FiveMonomials
def words : Fin 5 → List (Fin 2) :=
  ![[0,0,0,0,0,0,0,0], [0,0,0,0,0,0,1], [0,0,0,0,1,1], [0,0,1,1,1], [1,1,1,1]]
def weights : Fin 2 → ℝ := ![1,2]

private theorem pos (k : Fin 2) : 0 < weights k := by
  fin_cases k <;> norm_num [weights]

private theorem same (i : Fin 5) : (∑ k, weights k * (multi (words i) k:ℝ)) = 8 := by
  fin_cases i <;> norm_num [Fin.sum_univ_succ, weights, multi, words, List.count_cons]

private theorem diff : Function.Injective (fun i => multi (words i)) := by
  intro i j h
  have sep : ∀ u v, multi (words u) 1 = multi (words v) 1 → u = v := by decide
  exact sep i j (congrFun h 1)

def b : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 2
def A : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  LinearMap.pi fun j => LinearMap.proj ((![0,1,3,4] : Fin 4 → Fin 5) j)

theorem fails (C : ℝ) (hc : 0 ≤ C) :
    ∃ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    C * ((∫ x, |jet [0,0,0,0,0,0,0,0] f x|) + ((∫ x, |jet [0,0,0,0,0,0,1] f x|) +
       ((∫ x, |jet [0,0,1,1,1] f x|) + ∫ x, |jet [1,1,1,1] f x|))) <
       ∫ x, |jet [0,0,0,0,1,1] f x| := by
  by_contra! h
  have eqv := Ornstein.real (d:=1) words weights 8 C A b pos (by norm_num) hc same diff
  obtain ⟨c,_,eq⟩ := eqv.mp (by
    intro f hf hs
    simpa [A,b,Ornstein.realArray,words,Fin.sum_univ_succ] using h f hf hs)
  have bad := eq (![0,0,1,0,0] : Fin 5 → ℝ)
  norm_num [A,b,Fin.sum_univ_succ] at bad
end FiveMonomials
#check FiveMonomials.fails
#print axioms FiveMonomials.fails
