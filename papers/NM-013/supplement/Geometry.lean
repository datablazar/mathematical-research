import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Angular gaps, recovery on the constrained subspace and opposite frequencies. -/
open scoped InnerProductSpace
noncomputable section
namespace Angular
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem transverse (x v : H) (hv : ‖v‖ = 1) :
    ‖x - ⟪v,x⟫_ℝ • v‖^2 ≤ 2*‖x‖*(‖x‖ - ⟪v,x⟫_ℝ) := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x v,norm_smul,hv,
      Real.norm_eq_abs,mul_one,sq_abs]
  nlinarith only [sq_nonneg (‖x‖-⟪x,v⟫_ℝ)]

theorem two_angles {B : ℝ} (x u v : H) (hx : ‖x‖ ≤ B) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    B*‖u-v‖^2 ≤ 4*((B-⟪u,x⟫_ℝ)+(B-⟪v,x⟫_ℝ)) := by
  have p := parallelogram_law_with_norm ℝ u v
  rw [hu,hv] at p
  have h := (real_inner_le_norm (u+v) x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  rw [inner_add_left] at h
  have z := mul_nonneg ((norm_nonneg _).trans hx) (sq_nonneg (2-‖u+v‖))
  linarith only [h,z,congrArg (fun s => B*s) p]

-- Applied with B,C' the two averages of lengths and x,y the two vector averages.
theorem nearby {B B' C : ℝ} (x y u v : H) (hx : ‖x‖ ≤ B)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (sx : ⟪u,x⟫_ℝ = ‖x‖) (sy : ⟪v,y⟫_ℝ = ‖y‖)
    (hc : 0 ≤ C)
    (forward : ∀ w : H, ‖w‖=1 → B-⟪w,x⟫_ℝ ≤ C*(B'-⟪w,y⟫_ℝ))
    (back : ∀ w : H, ‖w‖=1 → B'-⟪w,y⟫_ℝ ≤ C*(B-⟪w,x⟫_ℝ)) :
    B*‖u-v‖^2 ≤ 4*(1+C^2)*(B-‖x‖) := by
  have h := two_angles x u v hx hu hv
  have a := forward v hv
  have b := back u hu
  have d := real_inner_le_norm u y
  rw [hu,one_mul] at d
  rw [sx] at h b
  rw [sy] at a
  have z := (show B'-‖y‖ ≤ C*(B-‖x‖) by linarith only [b,d])
  linarith only [h,a,mul_le_mul_of_nonneg_left z hc]

end

section
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

def recover (A : H →ₗ[ℂ] G) (v y : H) := y - (⟪A v,A y⟫_ℂ / ⟪A v,A v⟫_ℂ) • v

theorem recovery (A : H →ₗ[ℂ] G) (v z : H) (hv : A v ≠ 0) (hz : A z=0) :
    recover A v (z-⟪v,z⟫_ℂ • v) = z := by
  have ne : ⟪A v,A v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  unfold recover
  rw [map_sub,map_smul,hz,zero_sub,inner_neg_right,inner_smul_right,
    neg_div,mul_div_cancel_right₀ _ ne,neg_smul,sub_neg_eq_add,sub_add_cancel]
end

-- A row at a positive frequency and a row at the opposite frequency.
theorem stack {I : Type*} [Fintype I] (a b z : I → ℂ) :
    ((∑ j, a j * z j) = 0 ∧ (∑ j, b j * star (z j)) = 0) ↔
    ((∑ j, a j * z j) = 0 ∧ (∑ j, star (b j) * z j) = 0) := by
  apply and_congr_right
  intro _
  rw [← star_eq_zero]
  simp only [star_sum,star_mul,star_star,mul_comm]

end Angular
#print axioms Angular.nearby
#print axioms Angular.recovery
#print axioms Angular.stack
