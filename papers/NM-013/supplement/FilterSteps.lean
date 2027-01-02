import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite shift filter of Paper 13. The input sequence is real.
A product of stable factors acts on the first differences of the sequence.
The boundary consists of exactly one further difference per stable factor.
The Taylor argument below concerns coefficients on the two sides of zero.
Analytic regularity, kernel estimates and the PDE are outside this module.
-/

noncomputable section
open Finset

namespace FilterSteps

/-- One factor of the shift polynomial, with T taking k to k+1. -/
def step (η : ℝ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k - η * u (k + 1)

/-- The factors are applied from the head of the list onwards. -/
def cascade : List ℝ → (ℕ → ℝ) → (ℕ → ℝ)
  | [], u => u
  | η :: r, u => cascade r (step η u)

/-- An explicit estimate, independent of the interval and of the data. -/
def cost : List ℝ → ℝ
  | [] => 1
  | η :: r => 2 * cost r / (1 - η)

private theorem cost_ge_one (r : List ℝ) (hr : ∀ η ∈ r, 0 ≤ η ∧ η < 1) :
    1 ≤ cost r := by
  induction r with
  | nil => exact le_refl _
  | cons η r ih =>
    obtain ⟨h0, h1⟩ := hr η List.mem_cons_self
    have h := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
    rw [cost, le_div_iff₀ (sub_pos.mpr h1)]
    linarith only [h0, h]

private theorem shifted_sum (u : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) :
    (∑ k ∈ Ico i m, |u (k + 1)|) - (∑ k ∈ Ico i m, |u k|) =
      |u m| - |u i| := by
  rw [← sum_sub_distrib]
  exact sum_Ico_sub (fun k => |u k|) hi

/-- One backwards step, including the case of an empty interval. -/
theorem one_step (η : ℝ) (h0 : 0 ≤ η) (h1 : η < 1)
    (u : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) :
    (1 - η) * (∑ k ∈ Ico i m, |u k|) ≤
      (∑ k ∈ Ico i m, |step η u k|) + |u m| := by
  have ht : (∑ k ∈ Ico i m, |u k|) ≤
      (∑ k ∈ Ico i m, |step η u k|) + η * ∑ k ∈ Ico i m, |u (k + 1)| := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    simpa only [sub_zero, abs_mul, abs_of_nonneg h0, step] using
      abs_sub_le (u k) (η * u (k + 1)) 0
  have he := congrArg (fun z => η * z) (shifted_sum u i m hi)
  linarith only [ht, he, mul_nonneg h0 (abs_nonneg (u i)),
    mul_le_mul_of_nonneg_right h1.le (abs_nonneg (u m))]

private theorem boundary (η : ℝ) (h0 : 0 ≤ η) (h1 : η < 1)
    (u : ℕ → ℝ) (m n : ℕ) :
    (∑ k ∈ Ico m (m + n), |step η u k|) + |u m| ≤
      2 * ∑ k ∈ Ico m (m + (n + 1)), |u k| := by
  have ht : (∑ k ∈ Ico m (m + n), |step η u k|) ≤
      (∑ k ∈ Ico m (m + n), |u k|) + ∑ k ∈ Ico m (m + n), |u (k + 1)| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro k _
    apply (abs_sub (u k) (η * u (k + 1))).trans
    rw [abs_mul, abs_of_nonneg h0]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) h1.le) _
  have hm := Nat.le_add_right m n
  rw [← Nat.add_assoc, sum_Ico_succ_top hm]
  linarith only [ht, shifted_sum u m (m + n) hm, abs_nonneg (u (m + n))]

private theorem invert (r : List ℝ) (hr : ∀ η ∈ r, 0 ≤ η ∧ η < 1)
    (u : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) :
    (∑ k ∈ Ico i m, |u k|) ≤ cost r *
      ((∑ k ∈ Ico i m, |cascade r u k|) +
       ∑ k ∈ Ico m (m + r.length), |u k|) := by
  induction r generalizing u with
  | nil => simp [cascade, cost]
  | cons η r ih =>
    obtain ⟨h0, h1⟩ := hr η List.mem_cons_self
    have hs : ∀ x ∈ r, 0 ≤ x ∧ x < 1 := fun x hx => hr x (List.mem_cons_of_mem _ hx)
    have hc := cost_ge_one r hs
    have hc0 := le_trans zero_le_one hc
    have hb := mul_le_mul_of_nonneg_left (boundary η h0 h1 u m r.length) hc0
    have hf : 0 ≤ ∑ k ∈ Ico i m, |cascade r (step η u) k| :=
      sum_nonneg (fun _ _ => abs_nonneg _)
    rw [cost, cascade, List.length_cons, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h1)]
    linarith only [one_step η h0 h1 u i m hi, ih hs (step η u), hb,
      le_mul_of_one_le_left (abs_nonneg (u m)) hc, mul_nonneg hc0 hf]

/-- Invert any finite list of stable factors on the consecutive differences. -/
theorem backwards (r : List ℝ) (hr : ∀ η ∈ r, 0 ≤ η ∧ η < 1)
    (y : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) :
    (∑ k ∈ Ico i m, |y k - y (k + 1)|) ≤ cost r *
      ((∑ k ∈ Ico i m, |cascade (1 :: r) y k|) +
       ∑ k ∈ Ico m (m + r.length), |y k - y (k + 1)|) := by
  simpa only [cascade, step, one_mul] using invert r hr (step 1 y) i m hi

private theorem telescope (y : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) :
    |y i - y m| ≤ ∑ k ∈ Ico i m, |y k - y (k + 1)| := by
  rw [abs_sub_comm, ← sum_Ico_sub y hi]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun k _ => (abs_sub_comm _ _).le)

/-- Two sequences, as in the comparison of displaced averages.
The forcing estimate and the boundary oscillation estimate are inputs. -/
theorem paired_bound (r : List ℝ) (hr : ∀ η ∈ r, 0 ≤ η ∧ η < 1)
    (y y' : ℕ → ℝ) (i m : ℕ) (hi : i ≤ m) (U : ℕ → ℝ) (V : ℝ)
    (force : ∀ k ∈ Ico i m, |cascade (1 :: r) y k| + |cascade (1 :: r) y' k| ≤ U k)
    (tail : ∀ k ∈ Ico m (m + r.length),
      |y k - y (k + 1)| + |y' k - y' (k + 1)| ≤ V)
    (last : |y m - y' m| ≤ V) :
    |y i - y m| + |y' i - y' m| + |y m - y' m| ≤
      cost r * ((∑ k ∈ Ico i m, U k) + r.length * V) + V := by
  have hf := sum_le_sum force
  have ht := sum_le_sum tail
  rw [sum_add_distrib] at hf ht
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.add_sub_cancel_left] at ht
  have hc := mul_le_mul_of_nonneg_left (add_le_add hf ht) (le_trans zero_le_one (cost_ge_one r hr))
  linarith only [telescope y i m hi, telescope y' i m hi,
    backwards r hr y i m hi, backwards r hr y' i m hi, hc, last]

/-- The smoothing order is a. The even power of the coarsened coordinate is p.
The constant mode is handled separately by the leading factor 1−T. -/
def indices (a p : ℕ) : List ℕ :=
  (List.range (p / 2 - 1)).map (fun j => 2 * (j + 1)) ++
  (List.range (p / 2)).map (fun j => 2 * a - 1 + 2 * j)

def dyadic (a p : ℕ) : List ℝ :=
  (indices a p).map (fun d => ((2 : ℝ) ^ d)⁻¹)

/-- The exact list used in the argument supplies p−1 stable factors. -/
theorem dyadic_valid (a p : ℕ) (ha : 0 < a) (hp : 2 ≤ p) (he : p % 2 = 0) :
    (dyadic a p).length + 1 = p ∧ (∀ η ∈ dyadic a p, 0 ≤ η ∧ η < 1) := by
  constructor
  · simp only [dyadic, indices, List.length_map, List.length_append, List.length_range]
    omega
  intro η hη
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hη
  have hd0 : d ≠ 0 := by
    rcases List.mem_append.mp hd with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      omega
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      omega
  have hpow : 1 < (2 : ℝ) ^ d := one_lt_pow₀ one_lt_two hd0
  exact ⟨inv_nonneg.mpr (zero_le_one.trans hpow.le), inv_lt_one_of_one_lt₀ hpow⟩

/-- Evaluation of the shift polynomial at z. -/
def symbol : List ℝ → ℝ → ℝ
  | [], _ => 1
  | η :: r, z => (1 - η * z) * symbol r z

private theorem geometric (r : List ℝ) (z c : ℝ) (k : ℕ) :
    cascade r (fun j => c * z ^ j) k = symbol r z * (c * z ^ k) := by
  induction r generalizing c with
  | nil => simp [cascade, symbol]
  | cons η r ih =>
    have h : step η (fun j => c * z ^ j) =
        fun j => ((1 - η * z) * c) * z ^ j := by
      funext j
      rw [step, pow_succ]
      ring
    rw [cascade, h, ih, symbol]
    ring

/-- The multiplier on each Taylor monomial under the dilation by 2^j. -/
theorem dyadic_mode (r : List ℝ) (d k : ℕ) (c : ℝ) :
    cascade r (fun j => c * ((2 : ℝ) ^ j) ^ d) k =
      symbol r (2 ^ d) * (c * ((2 : ℝ) ^ k) ^ d) := by
  have h (j : ℕ) : ((2 : ℝ) ^ j) ^ d = ((2 : ℝ) ^ d) ^ j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  simp only [h]
  exact geometric r _ _ k

private theorem root (r : List ℝ) (z : ℝ) (hz : z ≠ 0) (hr : z⁻¹ ∈ r) :
    symbol r z = 0 := by
  induction r with
  | nil => simp at hr
  | cons η r ih =>
    rw [symbol]
    rcases List.mem_cons.mp hr with h | h
    · rw [← h, inv_mul_cancel₀ hz, sub_self, zero_mul]
    · rw [ih h, mul_zero]

private theorem listed (a p d : ℕ) (ha : 0 < a) (he : p % 2 = 0)
    (hd : (d % 2 = 0 ∧ d < p) ∨
      (d % 2 = 1 ∧ 2 * a - 1 ≤ d ∧ d ≤ p + 2 * a - 2)) :
    symbol (1 :: dyadic a p) (2 ^ d) = 0 := by
  apply root _ _ (pow_ne_zero d (ne_of_gt (zero_lt_two : (0 : ℝ) < 2)))
  by_cases hzero : d = 0
  · simp [hzero]
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨d, ?_, rfl⟩
  apply List.mem_append.mpr
  rcases hd with h | h
  · left
    apply List.mem_map.mpr
    exact ⟨d / 2 - 1, List.mem_range.mpr (by omega), by omega⟩
  · right
    apply List.mem_map.mpr
    exact ⟨(d - (2 * a - 1)) / 2, List.mem_range.mpr (by omega), by omega⟩

/-- Suppose the two one-sided coefficients x and y agree at even orders
and vanish at odd orders below 2a−1. The filtered coefficients vanish
below p and agree through p+2a−2, as needed before division by η^p. -/
theorem taylor (a p d : ℕ) (ha : 0 < a) (he : p % 2 = 0)
    (hd : d ≤ p + 2 * a - 2) (x y : ℝ) (even : d % 2 = 0 → x = y)
    (odd : d % 2 = 1 → d < 2 * a - 1 → x = 0 ∧ y = 0) :
    let w := symbol (1 :: dyadic a p) (2 ^ d)
    (d < p → w * x = 0 ∧ w * y = 0) ∧ w * x = w * y := by
  dsimp only
  by_cases h : d % 2 = 0
  · refine ⟨fun hp => ?_, congrArg _ (even h)⟩
    rw [listed a p d ha he (Or.inl ⟨h, hp⟩)]
    simp
  have hodd : d % 2 = 1 := by omega
  by_cases hl : d < 2 * a - 1
  · obtain ⟨hx, hy⟩ := odd hodd hl
    simp [hx, hy]
  · rw [listed a p d ha he (Or.inr ⟨hodd, not_lt.mp hl, hd⟩)]
    simp

end FilterSteps
#print axioms FilterSteps.one_step
#print axioms FilterSteps.backwards
#print axioms FilterSteps.paired_bound
#print axioms FilterSteps.dyadic_valid
#print axioms FilterSteps.dyadic_mode
#print axioms FilterSteps.taylor
