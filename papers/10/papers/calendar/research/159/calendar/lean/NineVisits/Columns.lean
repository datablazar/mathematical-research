import NineVisits.Window
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The data space is Euclidean nine-space. Centring is orthogonal projection
to the complement of the constants. Both actual sinusoid fits are identified
with the spans of centred integer columns by exact real trigonometry.
-/

noncomputable section
namespace NineVisits
open Real
open scoped RealInnerProductSpace

abbrev E := EuclideanSpace ℝ (Fin 9)
def ones : E := WithLp.toLp 2 (fun _ => 1)
def centered : Submodule ℝ E := (ℝ ∙ ones)ᗮ
abbrev H := ↥centered
def center : E →L[ℝ] H := centered.orthogonalProjectionOnto

theorem centering (x : E) (i : Fin 9) :
    (center x : E) i = x i - (∑ j, x j) / 9 := by
  change ((ℝ ∙ ones)ᗮ.starProjection x) i = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
  simp [ones, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq]

def samples (t : Dates) (g : ℕ → ℝ) : E := WithLp.toLp 2 fun i => g (t i)

def pair (a b : H) : Submodule ℝ H := Submodule.span ℝ {a, b}

/-- The paper's actual sinusoid plane in the mean-zero subspace. -/
def fit (t : Dates) (f : ℝ) : Submodule ℝ H :=
  pair (center (samples t fun n => cos (2 * π * f * n)))
       (center (samples t fun n => sin (2 * π * f * n)))

def c4 (n : ℕ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0
def s4 (n : ℕ) : ℤ := if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
def c3 (n : ℕ) : ℤ := if n % 3 = 0 then 2 else -1
def s3 (n : ℕ) : ℤ := if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

def column (t : Dates) (g : ℕ → ℤ) : H := center (samples t fun n => g n)
def quarter (t : Dates) := pair (column t c4) (column t s4)
def third (t : Dates) := pair (column t c3) (column t s3)

theorem four_cycle (n : ℕ) :
    cos (2 * π * (1/4) * n) = c4 n ∧ sin (2 * π * (1/4) * n) = s4 n := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div n 4)
  push_cast at h
  have ha : 2 * π * (1/4) * n = π/2 * (↑(n % 4) : ℝ) + ↑(n / 4) * (2 * π) := by
    linear_combination -(π/2) * h
  rw [ha, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  unfold c4 s4
  have hm := Nat.mod_lt n (by decide : 0 < 4)
  generalize n % 4 = j at hm ⊢
  interval_cases j <;> norm_num
  · rw [show π / 2 * 3 = π / 2 + π by ring, cos_add_pi, sin_add_pi]
    simp

theorem three_cycle (n : ℕ) :
    cos (2 * π * (1/3) * n) = (1/2 : ℝ) * c3 n ∧
    sin (2 * π * (1/3) * n) = (√3/2) * s3 n := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (Nat.mod_add_div n 3)
  push_cast at h
  have ha : 2 * π * (1/3) * n = 2 * π / 3 * (↑(n % 3) : ℝ) + ↑(n / 3) * (2 * π) := by
    linear_combination -(2 * π / 3) * h
  rw [ha, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  unfold c3 s3
  have hm := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = j at hm ⊢
  interval_cases j <;> norm_num
  · rw [show 2 * π / 3 = π - π/3 by ring, cos_pi_sub, sin_pi_sub]
    norm_num [cos_pi_div_three, sin_pi_div_three]
  · rw [show 2 * π / 3 * 2 = π/3 + π by ring, cos_add_pi, sin_add_pi]
    norm_num [cos_pi_div_three, sin_pi_div_three]

theorem fit_quarter (t : Dates) : fit t (1/4) = quarter t := by
  have hc : (fun n : ℕ => cos (2 * π * (1/4) * n)) = fun n => (c4 n : ℝ) :=
    funext fun n => (four_cycle n).1
  have hs : (fun n : ℕ => sin (2 * π * (1/4) * n)) = fun n => (s4 n : ℝ) :=
    funext fun n => (four_cycle n).2
  rw [fit, hc, hs]
  rfl

theorem fit_third (t : Dates) : fit t (1/3) = third t := by
  have hc : samples t (fun n => cos (2 * π * (1/3) * n)) =
      (1/2 : ℝ) • samples t (fun n => c3 n) := by
    ext i
    exact (three_cycle (t i)).1
  have hs : samples t (fun n => sin (2 * π * (1/3) * n)) =
      (√3/2) • samples t (fun n => s3 n) := by
    ext i
    exact (three_cycle (t i)).2
  have h1 : IsUnit (1/2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h2 : IsUnit (√3/2) := isUnit_iff_ne_zero.mpr (by positivity)
  rw [fit, hc, hs, map_smul, map_smul, third, pair, pair, Submodule.span_insert,
    Submodule.span_insert (column t c3), Submodule.span_singleton_smul_eq h1,
    Submodule.span_singleton_smul_eq h2]
  rfl

end NineVisits
