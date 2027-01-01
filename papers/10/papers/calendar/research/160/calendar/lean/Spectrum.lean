module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt

/-!
# Recovering principal cosines with multiplicity

Reflection at the supplied list length turns every factor into a monic linear
polynomial. This retains a zero root for each cosine equal to one, even when the
original polynomial has degree smaller than the supplied length.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open Polynomial

/-- The determinant polynomial in the squared principal sines. -/
def spectrum (c : List ℝ) : ℝ[X] := (c.map (fun t => 1 + C (1 - t^2) * X)).prod

/-- Principal cosines use the nonnegative branch. -/
def Valid (c : List ℝ) : Prop := ∀ t ∈ c, t ∈ Set.Icc (0 : ℝ) 1

@[simp]
theorem spectrum_nil : spectrum [] = 1 := by simp [spectrum]

theorem spectrum_cons (t : ℝ) (c : List ℝ) :
    spectrum (t :: c) = (1 + C (1 - t^2) * X) * spectrum c := by
  simp [spectrum]

/-- On the integration domain all factors are at least one. -/
theorem spectrum_pos {c : List ℝ} (hc : Valid c) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ (spectrum c).eval x := by
  induction c with
  | nil => simp
  | cons t c ih =>
    have ht := hc t List.mem_cons_self
    rw [spectrum_cons, eval_mul, eval_add, eval_one, eval_mul, eval_C, eval_X]
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht.1 ht.2)) hx))
      (ih fun y hy => hc y (List.mem_cons_of_mem t hy))

private theorem factor_degree (t : ℝ) :
    (1 + C (1 - t^2) * X).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le ..).trans natDegree_X_le)

theorem spectrum_degree (c : List ℝ) : (spectrum c).natDegree ≤ c.length := by
  induction c with
  | nil => simp
  | cons t c ih =>
    rw [spectrum_cons, List.length_cons, Nat.add_comm]
    exact natDegree_mul_le_of_le (factor_degree t) ih

/-- Reflect at the rank even if unit cosines lower the polynomial's degree. -/
theorem reflect_spectrum (c : List ℝ) :
    reflect c.length (spectrum c) = (c.map (fun t => X - C (t^2 - 1))).prod := by
  induction c with
  | nil => simp [reflect_one]
  | cons t c ih =>
    rw [spectrum_cons, List.length_cons, Nat.add_comm,
      reflect_mul _ _ (factor_degree t) (spectrum_degree c), ih, reflect_add,
      reflect_one, pow_one, reflect_C_mul, reflect_one_X, mul_one, List.map_cons,
      List.prod_cons, ← neg_sub 1 (t^2), C_neg, sub_neg_eq_add]

/-- Apply the nonnegative square root to each root shifted by one. -/
theorem spectrum_inverse {c : List ℝ} (hc : Valid c) :
    (reflect c.length (spectrum c)).roots.map (fun r => Real.sqrt (r + 1)) =
      (c : Multiset ℝ) := by
  rw [reflect_spectrum]
  have hroots : (c.map (fun t => X - C (t^2 - 1))).prod.roots =
      (c : Multiset ℝ).map (fun t => t^2 - 1) := by
    simpa only [Multiset.map_coe, Multiset.prod_coe, List.map_map, Function.comp_def]
      using roots_multiset_prod_X_sub_C ((c : Multiset ℝ).map (fun t => t^2 - 1))
  rw [hroots, Multiset.map_map]
  refine (Multiset.map_congr (g := id) rfl ?_).trans (Multiset.map_id _)
  intro t ht
  rw [Function.comp_apply, sub_add_cancel, Real.sqrt_sq (hc t (Multiset.mem_coe.mp ht)).1]
  rfl

/-- At fixed rank the spectrum identifies the full multiset of principal cosines. -/
theorem recover {c b : List ℝ} (hc : Valid c) (hb : Valid b)
    (hl : c.length = b.length) (he : spectrum c = spectrum b) : c.Perm b := by
  apply Multiset.coe_eq_coe.mp
  rw [← spectrum_inverse hc, ← spectrum_inverse hb, hl, he]

end CalendarLaw
