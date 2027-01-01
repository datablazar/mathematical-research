module
public import BlueSkies.CoverageNextOddBound
public import BlueSkies.CoverageNextCycleUpper

/-! Supplement on the sharp value when the number of extra rows is d + 1. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

def power (d : ℕ) : ℝ := (1/2 : ℝ)^(d-1)
def gain (d : ℕ) : ℝ := (1+2*power d)/(108+72*power d)
def target (d : ℕ) : ℝ := d/3 + 1/12 - gain d
def value (d : ℕ) : ℝ := 1-1/(2*(d:ℝ)-target d)

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]

/-- All deficits here are twice the contributions to F-W. -/
structure Near (c a : J → Fin d) (v : J → ℝ) : Prop extends Frame c a where
  solve : Solves (entry c a) v
  balanced : ∀ i, deg c a i = 2 ∨ deg c a i = 3
  small : ∑ i, deficit c a v i < 1/50
  pos : ∀ j, 0 < v j

/-- Double edge u,w closes the path with vertices p 0,...,p (d-1).
The edge j i joins p (i-1) and p i, for i from 1 to d-1. -/
structure Strip (c a : J → Fin d) where
  p : ℕ → Fin d
  j : ℕ → J
  u : J
  w : J
  sep : u ≠ w
  perm : Function.Bijective (fun i : Fin d => p i.val)
  start : star c a (p 0) = {u,w,j 1}
  finish : star c a (p (d-1)) = {u,w,j (d-1)}
  inner : ∀ i : ℕ, 1 ≤ i → i+1 < d → star c a (p i) = {j i,j (i+1)}
  high : deg c a (p 0) = 3 ∧ deg c a (p (d-1)) = 3
  low : ∀ i : ℕ, 1 ≤ i → i+1 < d → deg c a (p i) = 2

end BlueSkies.CoverageScales.Triples.Extra
