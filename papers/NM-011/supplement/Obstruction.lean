import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 1. The obstruction uses only three directional bounds.
All functions are real and only their values in an open cube matter.
Hölder continuity on the cube implies these bounds by reflection,
with the factor 2^β absorbed into K. -/
open Filter Topology
namespace Division

def Solves (A B C : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ x y z : ℝ, |x| < r → |y| < r → |z| < r →
    x*y*z = y^2*z*A x y z + x^2*B x y z + x*z^2*C x y z

def ReflectX (f : ℝ → ℝ → ℝ → ℝ) (r K β : ℝ) : Prop :=
  ∀ x y z : ℝ, 0 < x → x < r → |y| < r → |z| < r →
    |f x y z - f (-x) y z| ≤ K*x^β

def ReflectY (f : ℝ → ℝ → ℝ → ℝ) (r K β : ℝ) : Prop :=
  ∀ x y z : ℝ, |x| < r → 0 < y → y < r → |z| < r →
    |f x y z - f x (-y) z| ≤ K*y^β

theorem cancellation {A B C : ℝ → ℝ → ℝ → ℝ} {r K β : ℝ}
    (h : Solves A B C r) (ha : ReflectX A r K β) (hb : ReflectX B r K β)
    (hc : ReflectY C r K β) {x y z : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (xr : x < r) (yr : y < r) (zr : z < r) :
    2*(x*y*z) ≤ K*(y^2*z*x^β + x^2*x^β + x*z^2*y^β) := by
  have xp : |x| < r := by rwa [abs_of_pos hx]
  have xm : |-x| < r := by rwa [abs_neg]
  have yp : |y| < r := by rwa [abs_of_pos hy]
  have ym : |-y| < r := by rwa [abs_neg]
  have zp : |z| < r := by rwa [abs_of_pos hz]
  have a := mul_le_mul_of_nonneg_left
    (add_le_add (abs_le.mp (ha x y z hx xr yp zp)).2
      (neg_le.mp (abs_le.mp (ha x (-y) z hx xr ym zp)).1)) (show 0 ≤ y^2*z by positivity)
  have b := mul_le_mul_of_nonneg_left
    (add_le_add (abs_le.mp (hb x y z hx xr yp zp)).2
      (neg_le.mp (abs_le.mp (hb x (-y) z hx xr ym zp)).1)) (sq_nonneg x)
  have c := mul_le_mul_of_nonneg_left
    (add_le_add (abs_le.mp (hc x y z xp hy yr zp)).2
      (abs_le.mp (hc (-x) y z xm hy yr zp)).2) (show 0 ≤ x*z^2 by positivity)
  linarith only [a,b,c,h x y z xp yp zp,h (-x) y z xm yp zp,
    h x (-y) z xp ym zp,h (-x) (-y) z xm ym zp]

private theorem power_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ => t^p) (𝓝[>] 0) (𝓝 0) := by
  have ht := (Real.continuous_rpow_const hp.le).continuousAt (x := 0)
  simpa only [Real.zero_rpow hp.ne'] using ht.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

private theorem path {t q β : ℝ} (ht : 0 < t) (hq : q*q+2*q=2) :
    (t^q)^2*t^(q*q)*t^β + t^2*t^β + t*(t^(q*q))^2*(t^q)^β =
    t*t^q*t^(q*q)*(t^(β+q-1) + t^(β+q-1) + t^(q*(β+q-1))) := by
  have two : ∀ u : ℝ, u^2 = u^(2:ℝ) := by intro u; norm_cast
  rw [mul_add, mul_add, two (t^q), two t, two (t^(q*q)),
      ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le]
  have e : t*t^q = t^((1:ℝ)+q) := by rw [Real.rpow_add ht, Real.rpow_one]
  have f : t*t^(q*q*2) = t^((1:ℝ)+q*q*2) := by rw [Real.rpow_add ht, Real.rpow_one]
  rw [e, f]
  simp only [← Real.rpow_add ht]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · apply congrArg (fun b : ℝ => t^b); ring
    · apply congrArg (fun b : ℝ => t^b); linarith
  · apply congrArg (fun b : ℝ => t^b); ring

theorem exponent_bound {A B C : ℝ → ℝ → ℝ → ℝ} {r K β : ℝ}
    (hr : 0 < r) (h : Solves A B C r)
    (ha : ReflectX A r K β) (hb : ReflectX B r K β) (hc : ReflectY C r K β) :
    β ≤ 2-Real.sqrt 3 := by
  by_contra! hβ
  let q := Real.sqrt 3 - 1
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  have hq : 0 < q := by unfold q; nlinarith
  have he : q*q+2*q=2 := by unfold q; nlinarith
  have hbq : 0 < β+q-1 := by unfold q; linarith
  have ht := power_zero hbq
  have hv := power_zero (mul_pos hq hbq)
  have hlim : Tendsto (fun t : ℝ => K*(t^(β+q-1)+t^(β+q-1)+t^(q*(β+q-1))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht.add ht).add hv).const_mul K
  obtain ⟨t, ht0, tr, yr, zr, small⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0)).and
      ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t < r from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)).and
      (((power_zero hq).eventually (gt_mem_nhds hr)).and
      (((power_zero (mul_pos hq hq)).eventually (gt_mem_nhds hr)).and
      (hlim.eventually (gt_mem_nhds (show (0:ℝ)<2 by norm_num))))))).exists
  change 0 < t at ht0
  have c := cancellation h ha hb hc ht0 (Real.rpow_pos_of_pos ht0 q)
    (Real.rpow_pos_of_pos ht0 (q*q)) tr yr zr
  rw [path ht0 he, mul_left_comm K, mul_comm (2:ℝ)] at c
  exact (not_lt_of_ge (le_of_mul_le_mul_left c (by positivity))) small

end Division
#print axioms Division.cancellation
#print axioms Division.exponent_bound
