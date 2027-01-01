import Construction
import Obstruction

/-! The sharp Hölder exponent for the explicit real equation in Theorem 1.1.
OnCube is the Hölder estimate with max distance. For positive exponents
using every upper bound δ for that distance is equivalent by monotonicity.
The semialgebraicity assertions are not part of the verified statement. -/
namespace Division

def Exponents : Set ℝ := {β | 0 < β ∧
  ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∃ A B C : ℝ → ℝ → ℝ → ℝ,
    Solves A B C r ∧ OnCube A r K β ∧ OnCube B r K β ∧ OnCube C r K β}

private theorem xbound {f : ℝ → ℝ → ℝ → ℝ} {r K β : ℝ} (h : OnCube f r K β) :
    ReflectX f r (K*2^β) β := by
  intro x y z hx xr yr zr
  have xp : |x| < r := by rwa [abs_of_pos hx]
  have xm : |-x| < r := by rwa [abs_neg]
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hx.le]
  apply h x y z (-x) y z _ xp yr zr xm yr zr
  · rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  · rw [sub_self,abs_zero]; positivity
  · rw [sub_self,abs_zero]; positivity

private theorem ybound {f : ℝ → ℝ → ℝ → ℝ} {r K β : ℝ} (h : OnCube f r K β) :
    ReflectY f r (K*2^β) β := by
  intro x y z xr hy yr zr
  have yp : |y| < r := by rwa [abs_of_pos hy]
  have ym : |-y| < r := by rwa [abs_neg]
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hy.le]
  apply h x y z x (-y) z _ xr yp zr xr ym zr
  · rw [sub_self,abs_zero]; positivity
  · rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  · rw [sub_self,abs_zero]; positivity

theorem sharp : IsGreatest Exponents (2-Real.sqrt 3) := by
  constructor
  · let q := Real.sqrt 3 - 1
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have hp := Real.sqrt_nonneg 3
    have hq : Range q := by
      unfold q; constructor <;> nlinarith
    rw [show 2-Real.sqrt 3 = 1-q by unfold q; ring]
    refine ⟨sub_pos.mpr hq.lt,1,11,by norm_num,by norm_num,first q,middle q,last q,?_,construction hq⟩
    exact fun x y z _ _ _ => identity hq x y z
  · rintro β ⟨_,r,K,hr,_,A,B,C,h,ha,hb,hc⟩
    exact exponent_bound hr h (xbound ha) (xbound hb) (ybound hc)

end Division

#print axioms Division.sharp
