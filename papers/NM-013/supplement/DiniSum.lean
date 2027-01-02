import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open Finset

/-- Weighted cost of doubling resolutions. -/
theorem Spatial.condensed (w : ℕ → ℝ) (hw : Antitone w) (h0 : 0 ≤ w 0) (m : ℕ) :
    ∑ k ∈ range (m+1), (2:ℝ)^k * w (2^k) ≤ 2 * ∑ i ∈ range (2^m), w i := by
  induction m with
  | zero =>
    have h := hw (Nat.zero_le 1)
    simp only [Nat.zero_add, pow_zero, sum_range_one, one_mul]
    linarith
  | succ m ih =>
    have h : (2:ℝ)^m * w (2^(m+1)) ≤ ∑ i ∈ range (2^m), w (2^m+i) := by
      calc
        _ = ∑ _i ∈ range (2^m), w (2^(m+1)) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ ≤ _ := by
          refine sum_le_sum fun i hi => hw ?_
          rw [pow_succ, Nat.mul_two]
          exact Nat.add_le_add_left (Nat.le_of_lt (mem_range.mp hi)) _
    rw [sum_range_succ, pow_succ (2:ℝ), pow_succ (2:ℕ), Nat.mul_two, sum_range_add w]
    rw [pow_succ (2:ℕ), Nat.mul_two] at h
    linarith only [ih, h]
