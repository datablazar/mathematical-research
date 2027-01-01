import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! An explicit separate submean example for two complex coordinates.
This file checks the four-point inequality. The next file integrates it. -/
noncomputable section
namespace Separate
open Complex

def size (z w : ℂ) := Real.sqrt (‖z‖^2 + ‖w‖^2)
def witness (z w : ℂ) := ‖z-w‖ - size z w / 8

theorem size_sq (z w : ℂ) : size z w ^ 2 = ‖z‖^2 + ‖w‖^2 :=
  Real.sq_sqrt (by positivity)

theorem size_ge (z w : ℂ) : ‖z‖ ≤ size z w ∧ ‖w‖ ≤ size z w :=
  ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

-- A tangent lower bound, with a quantitative transverse correction.
private theorem transverse {s r u d : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hsq : s^2 = u^2+r^2+2*u*d) (hd : d^2 ≤ r^2) (hle : s ≤ u+r) :
    r^2-d^2 ≤ 2*(u+r)*(s-u-d) := by
  have dh : d ≤ r := by nlinarith
  have ht : u+d ≤ s := by nlinarith
  have prod := mul_nonneg (show 0 ≤ s-u-d by linarith) (show 0 ≤ u+r+r-d-s by linarith)
  nlinarith only [hsq,prod]

private def dot (z h : ℂ) := z.re*h.re + z.im*h.im

private theorem norm_add_sq (z h : ℂ) :
    ‖z+h‖^2 = ‖z‖^2 + ‖h‖^2 + 2*dot z h := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,dot]
  ring

private theorem norm_sub_sq (z h : ℂ) :
    ‖z-h‖^2 = ‖z‖^2 + ‖h‖^2 - 2*dot z h := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,dot]
  ring

private theorem dot_sq (z h : ℂ) : dot z h ^ 2 + dot z (I*h) ^ 2 = ‖z‖^2 * ‖h‖^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply,dot]
  ring

private theorem pair (z h : ℂ) (d : ℝ) (eq : ‖z‖*d = dot z h) (hd : d^2 ≤ ‖h‖^2) :
    ‖h‖^2-d^2 ≤ (‖z‖+‖h‖)*(‖z+h‖+‖z-h‖-2*‖z‖) := by
  have hp : ‖z+h‖^2=‖z‖^2+‖h‖^2+2*‖z‖*d := by rw [norm_add_sq, ←eq]; ring
  have hm : ‖z-h‖^2=‖z‖^2+‖h‖^2+2*‖z‖*(-d) := by rw [norm_sub_sq, ←eq]; ring
  have p := transverse (norm_nonneg _) (norm_nonneg _) hp hd (norm_add_le _ _)
  have m := transverse (norm_nonneg _) (norm_nonneg _) hm (by simpa using hd) (norm_sub_le _ _)
  nlinarith only [p,m]

theorem norm_gain (z h : ℂ) :
    ‖h‖^2 ≤ (‖z‖+‖h‖)*(‖z+h‖+‖z-h‖+‖z+I*h‖+‖z-I*h‖-4*‖z‖) := by
  by_cases hz : z=0
  · subst z
    simp only [norm_zero,zero_add,zero_sub,norm_neg,norm_mul,norm_I,one_mul]
    nlinarith [sq_nonneg ‖h‖]
  have hn := norm_ne_zero_iff.mpr hz
  let d := dot z h / ‖z‖
  let e := dot z (I*h) / ‖z‖
  have de : d^2+e^2=‖h‖^2 := by
    unfold d e; rw [div_pow,div_pow, ← add_div, dot_sq]
    field_simp
  have p := pair z h d (mul_div_cancel₀ _ hn) (by nlinarith)
  have m := pair z (I*h) e (mul_div_cancel₀ _ hn) (by rw [norm_mul,norm_I,one_mul]; nlinarith)
  rw [norm_mul,norm_I,one_mul] at m
  linarith only [p,m,de]

private theorem size_pair (z w h : ℂ) :
    size (z+h) w ^ 2 + size (z-h) w ^ 2 = 2*(size z w ^ 2 + ‖h‖^2) := by
  rw [size_sq,size_sq,size_sq,norm_add_sq,norm_sub_sq]
  ring

theorem size_upper (z w h : ℂ) :
    size (z+h) w + size (z-h) w + size (z+I*h) w + size (z-I*h) w ≤
      4*Real.sqrt (size z w ^ 2 + ‖h‖^2) := by
  have hp := size_pair z w h
  have hm := size_pair z w (I*h)
  rw [norm_mul,norm_I,one_mul] at hm
  let s := Real.sqrt (size z w ^ 2 + ‖h‖^2)
  have hs : s^2 = size z w ^ 2 + ‖h‖^2 := Real.sq_sqrt (by positivity)
  have mean (a b c d : ℝ) (e : a^2+b^2+c^2+d^2 = 4*s^2) :
      a+b+c+d ≤ 4*s := by
    have v : 0 ≤ s := Real.sqrt_nonneg _
    have t : (a+b+c+d)^2 ≤ (4*s)^2 := by
      nlinarith only [e,sq_nonneg (a-b),sq_nonneg (c-d),sq_nonneg (a+b-c-d)]
    nlinarith only [t,v]
  apply mean
  linarith only [hp,hm,hs]

private theorem scalar_compare {s r u t g : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (hst : s^2 = t^2 + r^2) (hs : 0 ≤ s) (hut : u ≤ 2*t)
    (gain : r^2 ≤ (u+r)*g) : s-t ≤ 2*g := by
  have hp : 0 < u+r := by linarith
  have ht : 0 ≤ t := by linarith
  have a : r ≤ s := by nlinarith
  have b : t ≤ s := by nlinarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [gain,hst,mul_nonneg (sub_nonneg.mpr b)
    (show 0 ≤ 2*(s+t)-(u+r) by linarith)]

theorem four (z w h : ℂ) :
    4*witness z w ≤ witness (z+h) w + witness (z-h) w +
      witness (z+I*h) w + witness (z-I*h) w := by
  by_cases hh : h=0
  · subst h; simp; ring_nf; exact le_rfl
  have g := norm_gain (z-w) h
  have e : ‖z-w‖ ≤ 2*size z w := by
    linarith only [norm_sub_le z w,(size_ge z w).1,(size_ge z w).2]
  have sc := scalar_compare (norm_nonneg _) (norm_pos_iff.mpr hh)
    (Real.sq_sqrt (show 0 ≤ size z w ^ 2 + ‖h‖^2 by positivity))
    (Real.sqrt_nonneg _) e g
  unfold witness
  rw [show z+h-w=z-w+h by ring,show z-h-w=z-w-h by ring,
    show z+I*h-w=z-w+I*h by ring,show z-I*h-w=z-w-I*h by ring]
  linarith only [sc,size_upper z w h]

end Separate
#print axioms Separate.four
