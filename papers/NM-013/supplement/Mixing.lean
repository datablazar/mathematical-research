import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-- Interpolate at the last level before a first crossing. -/
theorem Spatial.interpolate (f g F G a b c : ℝ) (hfg : 0 < f) (hg : 0 < g)
    (hab : a ≤ b) (hc : 0 < c) (hc' : c ≤ 1)
    (hF : c*f ≤ F) (hG : c*g ≤ G) (low : f ≤ b*g) (high : a*G ≤ F) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, let u := (1-t)*f + t*F
                           let v := (1-t)*g + t*G
                           a*v ≤ u ∧ u ≤ b*v ∧ c*f ≤ u ∧ c*g ≤ v := by
  have forward (x y t : ℝ) (hx : 0 < x) (hy : c*x ≤ y) (ht : 0 ≤ t) (ht' : t ≤ 1) :
      c*x ≤ (1-t)*x + t*y := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hx.le hc') (sub_nonneg.mpr ht')
    linarith only [h1,mul_le_mul_of_nonneg_left hy ht]
  by_cases h : a*g ≤ f
  · refine ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact ⟨h,low,mul_le_of_le_one_left hfg.le hc',mul_le_of_le_one_left hg.le hc'⟩
  let t := (a*g-f) / (a*g-f + (F-a*G))
  have hd : 0 < a*g-f + (F-a*G) := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : (1-t)*f+t*F = a*((1-t)*g+t*G) := by
    unfold t
    field_simp
    ring
  have hu := forward f F t hfg hF ht ht'
  have hv := forward g G t hg hG ht ht'
  refine ⟨t,⟨ht,ht'⟩,he.ge,?_,hu,hv⟩
  rw [he]
  exact mul_le_mul_of_nonneg_right hab ((mul_pos hc hg).le.trans hv)
