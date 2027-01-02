import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

open Finset

namespace Angular

/-- Abel summation for moving linear functionals. The terminal term tends to
zero in the application. With H_k = L_k - L_{k+1} the second difference has
the order D_k - D_{k+1}, evaluated on L_{k+1}. -/
theorem moving {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : ℕ → V →ₗ[ℝ] ℝ) (L : ℕ → V) (n : ℕ) :
    D 0 (L 0) =
      (∑ k ∈ range n, D k (L k - L (k+1))) +
      (∑ k ∈ range n, (D k - D (k+1)) (L (k+1))) + D n (L n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, map_sub, LinearMap.sub_apply]
    linarith only [ih]

end Angular

