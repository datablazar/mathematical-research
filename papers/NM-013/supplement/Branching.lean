import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A two-successor recurrence with delays 1 and h. Each successor uses at most
half of the discounted future forcing. The bound on the terminal states is
uniform in time, so the remainder decays even for an infinite expansion.
The estimates on successor sizes and the recurrence are hypotheses.
-/

set_option warningAsError true

open Filter
open scoped Topology

namespace Branching

variable {E : Type*} {w : E → ℝ} {B : E → E} {S : ℕ → E → E} {h : ℕ}
  {f : ℕ → E → ℝ} {F : ℕ → ℝ} {M C : ℝ}
  (hh : 1 ≤ h) (hw : ∀ x, 0 ≤ w x)
  (hB : ∀ x, w (B x) ≤ w x / 8)
  (hS : ∀ k x, w (S k x) ≤ (1/4 : ℝ)^h * w x / 2)
  (hrec : ∀ k x, f k x ≤ f (k+1) (B x) + f (k+h) (S k x) + w x * F k)
  (hM : 0 ≤ M) (hbound : ∀ k x, f k x ≤ M * w x)
  (hF : ∀ k, 0 ≤ F k) (hC : ∀ k, F k ≤ C)

include hh hw hB hS hrec hM hbound hF hC

/-- At depth n the remaining terminal contribution costs at most
`M * w x * (1/4)^n`. The starting time k may be arbitrary. -/
theorem depth (n k : ℕ) (x : E) :
    f k x ≤ w x * (∑' j : ℕ, (1/4 : ℝ)^j * F (k+j)) + M * w x * (1/4 : ℝ)^n := by
  let H (i : ℕ) := ∑' j : ℕ, (1/4 : ℝ)^j * F (i+j)
  have pos (i j : ℕ) : 0 ≤ (1/4 : ℝ)^j * F (i+j) :=
    mul_nonneg (by positivity) (hF _)
  have hs (i : ℕ) : Summable (fun j : ℕ => (1/4 : ℝ)^j * F (i+j)) := by
    refine Summable.of_nonneg_of_le (pos i)
      (fun j => mul_le_mul_of_nonneg_left (hC (i+j)) (by positivity)) ?_
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right C
  have hH (i : ℕ) : 0 ≤ H i := tsum_nonneg (pos i)
  have split (i : ℕ) : H i = F i + (1/4 : ℝ) * H (i+1) := by
    unfold H
    rw [(hs i).tsum_eq_zero_add, pow_zero, one_mul, Nat.add_zero, ← tsum_mul_left]
    congr 1
    apply tsum_congr
    intro j
    rw [pow_succ', mul_assoc, Nat.add_assoc i 1 j, Nat.add_comm 1 j]
  -- Discarding the intervening nonnegative terms only reduces the tail.
  have delay (i d : ℕ) (hd : 1 ≤ d) :
      (1/4 : ℝ)^d * H (i+d) ≤ (1/4 : ℝ) * H (i+1) := by
    induction d, hd using Nat.le_induction with
    | base => simp
    | succ d _ ih =>
      rw [Nat.add_succ, pow_succ, mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left
        (show (1/4 : ℝ) * H (i+d+1) ≤ H (i+d) by linarith only [split (i+d), hF (i+d)])
        (by positivity)) ih
  have small : (1/4 : ℝ)^h ≤ 1/4 := by
    simpa using pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1/4 by norm_num)
      (by norm_num) hh
  change f k x ≤ w x * H k + M * w x * (1/4 : ℝ)^n
  induction n generalizing k x with
  | zero =>
    rw [pow_zero, mul_one]
    exact (hbound k x).trans (le_add_of_nonneg_left (mul_nonneg (hw x) (hH k)))
  | succ n ih =>
    have future : w (B x) * H (k+1) + w (S k x) * H (k+h) + w x * F k ≤ w x * H k := by
      linarith only [mul_le_mul_of_nonneg_right (hB x) (hH (k+1)),
        mul_le_mul_of_nonneg_right (hS k x) (hH (k+h)),
        mul_le_mul_of_nonneg_left (delay k h hh) (hw x),
        congrArg (w x * ·) (split k)]
    have children : w (B x) + w (S k x) ≤ w x / 4 := by
      linarith only [hB x, hS k x, mul_le_mul_of_nonneg_right small (hw x)]
    have tail := mul_le_mul_of_nonneg_right children
      (show 0 ≤ M * (1/4 : ℝ)^n by positivity)
    rw [pow_succ]
    linarith only [hrec k x, ih (k+1) (B x), ih (k+h) (S k x), future, tail]

/-- The infinite discounted estimate follows from the finite expansion.
No convergence assumption on the successor tree is needed. -/
theorem delayed (x : E) :
    f 0 x ≤ w x * ∑' k : ℕ, (1/4 : ℝ)^k * F k := by
  have ht : Tendsto (fun n : ℕ => (1/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have lim := (tendsto_const_nhds (x := w x * ∑' k : ℕ, (1/4 : ℝ)^k * F k)).add
    (ht.const_mul (M * w x))
  rw [mul_zero, add_zero] at lim
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n => by
    simpa only [Nat.zero_add] using depth hh hw hB hS hrec hM hbound hF hC n 0 x

end Branching
