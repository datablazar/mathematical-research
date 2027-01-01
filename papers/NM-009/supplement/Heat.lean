import Ornstein

/-! Nonvacuous test of mixed orders. With weights (1,2), no uniform
L¹ bound for the second spatial derivative by the heat operator holds
on compactly supported smooth functions. Including the time derivative
as a second comparison gives sharp constant one. -/
open MeasureTheory Reduction.Jets
open scoped ContDiff
noncomputable section
namespace Ornstein.Heat

def words : Bool → List (Fin 2)
  | false => [0,0]
  | true => [1]

def weights : Fin 2 → ℝ := ![1,2]

private theorem pos (k : Fin 2) : 0 < weights k := by
  fin_cases k <;> norm_num [weights]

private theorem same (i : Bool) : (∑ k, weights k * (multi (words i) k:ℝ)) = 2 := by
  cases i <;> norm_num [Fin.sum_univ_two,weights,multi,words,List.count_cons]

private theorem diff : Function.Injective (fun i => multi (words i)) := by
  intro i j h
  have test := congrFun h 0
  cases i <;> cases j <;> simp [multi,words] at test ⊢

def xx : (Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj false
def time : (Bool → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj true

theorem heat_fails (C : ℝ) (hc : 0 ≤ C) :
    ∃ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      C * (∫ x, |jet [1] f x - jet [0,0] f x|) < ∫ x, |jet [0,0] f x| := by
  let A : (Bool → ℝ) →ₗ[ℝ] (Unit → ℝ) := LinearMap.pi fun _ => time - xx
  by_contra! h
  have test := real (d:=1) words weights 2 C A xx pos (by norm_num) hc same diff
  obtain ⟨c,_,eq⟩ := test.mp (by
    intro f hf hs
    simpa [A,xx,time,realArray,words] using h f hf hs)
  have bad := eq (fun _ => 1)
  simp [A,time,xx] at bad

theorem heat_pair (C : ℝ) (hc : 0 ≤ C) :
    (∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, |jet [0,0] f x|) ≤ C * ((∫ x, |jet [1] f x - jet [0,0] f x|) +
        ∫ x, |jet [1] f x|)) ↔ 1 ≤ C := by
  let A : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ) :=
    LinearMap.pi fun i => if i then time - xx else time
  have t := real (d:=1) words weights 2 C A xx pos (by norm_num) hc same diff
  constructor
  · intro h
    obtain ⟨c,hc',eq⟩ := t.mp (by
      intro f hf hs
      simpa [A,xx,time,realArray,words,Fintype.sum_bool] using h f hf hs)
    have one := eq (fun i => if i then 0 else 1)
    simp [A,xx,time] at one
    have val : c true = -1 := by linarith
    simpa [val] using hc' true
  intro one
  have out := t.mpr (by
    refine ⟨fun i => if i then -1 else 1,?_,?_⟩
    · intro i; cases i <;> simpa using one
    intro x
    simp [A,time,xx])
  intro f hf hs
  simpa [A,xx,time,realArray,words,Fintype.sum_bool] using out f hf hs

end Ornstein.Heat
