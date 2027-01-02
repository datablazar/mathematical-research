import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
set_option autoImplicit false

open Finset

-- Finite Abel inequality. Increments can be signed. Apply to differences of prefix costs.
theorem Spatial.prefix (x w : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (prefixBound : ∀ k ≤ n, ∑ i ∈ range k, x i ≤ C * k)
    (nonneg : ∀ i, 0 ≤ w i) (decr : ∀ i, w (i + 1) ≤ w i) :
    ∑ i ∈ range n, w i * x i ≤ C * ∑ i ∈ range n, w i := by
  have aux (k : ℕ) (hk : k ≤ n) :
      (∑ i ∈ range k, w i * x i) + w k * (C * k - ∑ i ∈ range k, x i)
        ≤ C * ∑ i ∈ range k, w i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := ih (Nat.le_of_succ_le hk)
      have h₂ := mul_le_mul_of_nonneg_right (decr k) (sub_nonneg.mpr (prefixBound _ hk))
      rw [sum_range_succ, Nat.cast_succ] at h₂
      simp only [sum_range_succ, Nat.cast_succ]
      linarith only [h₁, h₂]
  exact le_trans (le_add_of_nonneg_right
    (mul_nonneg (nonneg n) (sub_nonneg.mpr (prefixBound n le_rfl)))) (aux n le_rfl)
