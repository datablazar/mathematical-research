import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The finite Gram argument for the planar proof. In L²(μ) use the
characters as x i, and the constant 1 as u. No Fourier support is assumed. -/
open Finset
open scoped InnerProductSpace
namespace Planar
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma self_norm (v : H) : ‖⟪v,v⟫_ℂ‖ = ‖v‖^2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow]
  change ‖(↑‖v‖ : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- A symmetric nonnegative Gram majorant with bounded row sums. -/
theorem synthesis (s : Finset ι) (x : ι → H) (a : ι → ℂ) (R : ℝ)
    (rows : ∀ i ∈ s, ∑ j ∈ s, ‖⟪x i,x j⟫_ℂ‖ ≤ R) :
    ‖∑ i ∈ s, a i • x i‖^2 ≤ R * ∑ i ∈ s, ‖a i‖^2 := by
  let G := fun i j => ‖⟪x i,x j⟫_ℂ‖
  have symm (i j : ι) : G i j = G j i := by
    unfold G
    rw [← inner_conj_symm (x i) (x j), Complex.norm_conj]
  have row : (∑ i ∈ s, ∑ j ∈ s, ‖a i‖^2 * G i j) ≤ R * ∑ i ∈ s, ‖a i‖^2 := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← Finset.mul_sum, mul_comm R]
    exact mul_le_mul_of_nonneg_left (rows i hi) (sq_nonneg _)
  have col : (∑ i ∈ s, ∑ j ∈ s, ‖a j‖^2 * G i j) ≤ R * ∑ i ∈ s, ‖a i‖^2 := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) row
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm j i]
  rw [← self_norm, sum_inner]
  refine (norm_sum_le _ _).trans ?_
  have b : (∑ i ∈ s, ‖⟪a i • x i, ∑ j ∈ s, a j • x j⟫_ℂ‖) ≤
      ∑ i ∈ s, ∑ j ∈ s, (‖a i‖^2 * G i j + ‖a j‖^2 * G i j) / 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [inner_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj]
    have h : 0 ≤ G i j := norm_nonneg _
    change ‖a i‖ * (‖a j‖ * G i j) ≤ _
    nlinarith only [mul_nonneg (sq_nonneg (‖a i‖ - ‖a j‖)) h]
  apply b.trans
  simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
  linarith only [row,col]

theorem gram_bound (s : Finset ι) (ne : s.Nonempty) (x : ι → H) (u : H) (R : ℝ)
    (rows : ∀ i ∈ s, ∑ j ∈ s, ‖⟪x i,x j⟫_ℂ‖ ≤ R) :
    ∑ i ∈ s, ‖⟪x i,u⟫_ℂ‖^2 ≤ R * ‖u‖^2 := by
  let a := fun i => ⟪x i,u⟫_ℂ
  let y := ∑ i ∈ s, a i • x i
  let S := ∑ i ∈ s, ‖a i‖^2
  have sn : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have rn : 0 ≤ R := by
    obtain ⟨i,hi⟩ := ne
    exact (sum_nonneg fun j _ => norm_nonneg _).trans (rows i hi)
  have ident : ⟪y,u⟫_ℂ = (S : ℂ) := by
    unfold y S
    rw [sum_inner, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_smul_left]
    change _ * a i = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := norm_inner_le_norm (𝕜 := ℂ) y u
  rw [ident, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg sn] at h
  change S ≤ _
  rcases sn.eq_or_lt with e|pos
  · rw [← e]
    exact mul_nonneg rn (sq_nonneg _)
  have h2 := pow_le_pow_left₀ sn h 2
  rw [mul_pow] at h2
  have h3 : ‖y‖^2 ≤ R * S := synthesis s x a R rows
  apply le_of_mul_le_mul_right _ pos
  nlinarith only [h2, mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖u‖)]

/-- For characters of a positive measure of mass m.
The scaled hypothesis avoids division, including the empty family. -/
theorem characters (s : Finset ι) (x : ι → H) (u : H) (m : ℝ)
    (hu : ‖u‖^2 = m) (diag : ∀ i ∈ s, ‖x i‖^2 = m)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (s.card : ℝ) * ‖⟪x i,x j⟫_ℂ‖ ≤ m) :
    ∑ i ∈ s, ‖⟪x i,u⟫_ℂ‖^2 ≤ 2*m^2 := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · rw [e, sum_empty]; positivity
  have n : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ne
  have mn : 0 ≤ m := hu ▸ sq_nonneg ‖u‖
  have rows (i) (hi : i ∈ s) : ∑ j ∈ s, ‖⟪x i,x j⟫_ℂ‖ ≤ 2*m := by
    calc
      _ ≤ ∑ j ∈ s, ((if i=j then m else 0) + m/(s.card:ℝ)) := by
        refine sum_le_sum fun j hj => ?_
        by_cases h : i=j
        · subst j
          rw [ite_eq_left rfl, self_norm, diag i hi]
          exact le_add_of_nonneg_right (div_nonneg mn n.le)
        rw [ite_eq_right h, zero_add, le_div_iff₀ n, mul_comm]
        exact off i hi j hj h
      _ = 2*m := by
        rw [sum_add_distrib, sum_ite_eq, ite_eq_left hi, sum_const, nsmul_eq_mul,
          mul_div_cancel₀ _ n.ne', two_mul]
  have h := gram_bound s ne x u (2*m) rows
  rw [hu] at h
  exact h.trans_eq (by ring)

end Planar
