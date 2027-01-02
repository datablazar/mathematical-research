import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two square estimates for the tangent gap of a real power. Both follow
from weighted AM–GM on monomials of total degree p. No division by either
radius is needed, even at p = 1, where the zero exponent gives 0^0 = 1. -/

noncomputable section
namespace PowerGaps

/-- Tangent gap at a for the function x ↦ x^p on the nonnegative half-line. -/
def gap (p r a : ℝ) : ℝ := r^p - a^p - p * a^(p-1) * (r-a)

variable {p r a : ℝ}

private lemma split (hp : 1 ≤ p) (hr : 0 ≤ r) : r^p = r * r^(p-1) := by
  have h := Real.rpow_add_of_nonneg hr zero_le_one (sub_nonneg.mpr hp)
  rwa [show 1+(p-1) = p by ring, Real.rpow_one] at h

private lemma half_sq (hr : 0 ≤ r) (q : ℝ) : (r^(q/2))^2 = r^q := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr, div_mul_cancel₀ _ (by norm_num)]

/-- Interpolate two monomials with weighted mean exponent one on r. -/
private lemma interpolate (hr : 0 ≤ r) (ha : 0 ≤ a) (x y b c : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ p) (hy : 0 ≤ y) (hy' : y ≤ p)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < b+c) (hm : x*b + y*c = b+c) :
    (b+c) * r * a^(p-1) ≤ b * (r^x * a^(p-x)) + c * (r^y * a^(p-y)) := by
  have hb' := div_nonneg hb hs.le
  have hc' := div_nonneg hc hs.le
  have one : b/(b+c) + c/(b+c) = 1 := by rw [← add_div, div_self hs.ne']
  have m : x * (b/(b+c)) + y * (c/(b+c)) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hm, div_self hs.ne']
  have n : (p-x) * (b/(b+c)) + (p-y) * (c/(b+c)) = p-1 := by
    linarith only [m, congrArg (p * ·) one]
  have h := Real.geom_mean_le_arith_mean2_weighted hb' hc'
    (mul_nonneg (Real.rpow_nonneg hr x) (Real.rpow_nonneg ha (p-x)))
    (mul_nonneg (Real.rpow_nonneg hr y) (Real.rpow_nonneg ha (p-y))) one
  rw [Real.mul_rpow (Real.rpow_nonneg hr x) (Real.rpow_nonneg ha _),
    Real.mul_rpow (Real.rpow_nonneg hr y) (Real.rpow_nonneg ha _),
    ← Real.rpow_mul hr, ← Real.rpow_mul ha, ← Real.rpow_mul hr, ← Real.rpow_mul ha,
    mul_mul_mul_comm,
    ← Real.rpow_add_of_nonneg hr (mul_nonneg hx hb') (mul_nonneg hy hc'),
    ← Real.rpow_add_of_nonneg ha (mul_nonneg (sub_nonneg.mpr hx') hb')
      (mul_nonneg (sub_nonneg.mpr hy') hc'), m, n, Real.rpow_one] at h
  field_simp at h
  linarith only [h]

/-- The square weighted by the first radius needs no upper bound on p. -/
theorem radial (hp : 1 ≤ p) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    r * (r^((p-1)/2) - a^((p-1)/2))^2 ≤ gap p r a := by
  have h := interpolate (p := p) hr ha (1+(p-1)/2) 0 2 (p-1)
    (by linarith) (by linarith) le_rfl (by linarith) (by norm_num)
    (sub_nonneg.mpr hp) (by linarith) (by ring)
  rw [show p-(1+(p-1)/2) = (p-1)/2 by ring, Real.rpow_zero, sub_zero,
    Real.rpow_add_of_nonneg hr zero_le_one (by linarith : 0 ≤ (p-1)/2), Real.rpow_one,
    split hp ha] at h
  unfold gap
  rw [sub_sq, half_sq hr, half_sq ha, split hp hr, split hp ha]
  linarith only [h]

/-- The second square carries the degenerating factor p-1. -/
theorem half_power (hp : 1 ≤ p) (hp' : p ≤ 2) (hr : 0 ≤ r) (ha : 0 ≤ a) :
    (p-1) * (r^(p/2) - a^(p/2))^2 ≤ gap p r a := by
  have h := interpolate (p := p) hr ha p (p/2) (2-p) (2*(p-1))
    (by linarith) le_rfl (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by ring)
  rw [sub_self, Real.rpow_zero, show p-p/2 = p/2 by ring] at h
  unfold gap
  rw [sub_sq, half_sq hr, half_sq ha, split hp ha]
  linarith only [h]

/-- The coefficient 4 on the gap is attained at a = 0, p > 1 and |c| = 2. -/
theorem directed_sharp (hp : 1 ≤ p) (hr : 0 ≤ r) (ha : 0 ≤ a)
    {c : ℝ} (hc : |c| ≤ 2) :
    r^p * c^2 ≤ p * r * a^(p-1) * c^2 + 4 * gap p r a := by
  have h : 0 ≤ gap p r a := (mul_nonneg hr (sq_nonneg _)).trans (radial hp hr ha)
  have hc' : c^2 ≤ 4 := by
    simpa only [sq_abs, show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg c) hc 2
  have e : r^p ≤ p * r * a^(p-1) + gap p r a := by
    unfold gap
    rw [split hp ha]
    linarith only [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg ha (Real.rpow_nonneg ha (p-1)))]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg c), mul_le_mul_of_nonneg_left hc' h]

/-- First minimize the gap coefficient k, then the leading coefficient b.
The tests use c = 2 and successively a = 0 and a = 1. -/
theorem directed_optimal (hp : 1 < p) {b k : ℝ}
    (bound : ∀ r a c : ℝ, 0 ≤ r → 0 ≤ a → |c| ≤ 2 →
      r^p * c^2 ≤ b * r * a^(p-1) * c^2 + k * gap p r a) :
    4 ≤ k ∧ (k = 4 → p ≤ b) := by
  have hp0 := zero_lt_one.trans hp
  constructor
  · have h := bound 1 0 2 zero_le_one le_rfl (by norm_num)
    norm_num [gap, Real.zero_rpow hp0.ne', Real.zero_rpow (sub_pos.mpr hp).ne'] at h
    exact h
  intro eq
  subst k
  by_contra! hb
  have pos := sub_pos.mpr hb
  have h := bound (p/(p-b)) 1 2 (div_pos hp0 pos).le zero_le_one (by norm_num)
  unfold gap at h
  rw [Real.one_rpow, Real.one_rpow] at h
  linarith only [h, div_mul_cancel₀ p pos.ne']

theorem directed (hp : 1 ≤ p) (hp' : p ≤ 2) (hr : 0 ≤ r) (ha : 0 ≤ a)
    {c : ℝ} (hc : |c| ≤ 2) :
    r^p * c^2 ≤ 2 * r * a^(p-1) * c^2 + 8 * gap p r a := by
  have h : 0 ≤ gap p r a := (mul_nonneg hr (sq_nonneg _)).trans (radial hp hr ha)
  linarith only [directed_sharp hp hr ha hc, h, mul_le_mul_of_nonneg_right hp'
    (mul_nonneg (mul_nonneg hr (Real.rpow_nonneg ha (p-1))) (sq_nonneg c))]

end PowerGaps
