module
public import BlueSkies.CoverageNextFork

/-! The single degree-three exception already accounts for an extra 1/24.
Its local squares cost at least another 1/48 after the factor of one half. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin
variable {J : Type} [Fintype J] [LinearOrder J] {d m r : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ}

namespace Fork
variable (E : Fork c a)

theorem tip_cost (v : J → ℝ) :
    3/2 * (v E.x - unitPrice (deg c a E.k))^2 ≤ deficit c a v E.k := by
  rw [E.toFrame.local_error]
  rcases E.small_star with h|⟨y,ne,h⟩
  · have hc := E.toFrame.card E.k
    rw [h,card_singleton] at hc
    rw [h,sum_singleton,sum_singleton,←hc]
    unfold unitPrice f
    push_cast
    linarith only [sq_nonneg (v E.x-1/2)]
  have hc := E.toFrame.card E.k
  rw [h,card_pair ne] at hc
  rw [h,sum_pair ne,sum_pair ne,←hc]
  unfold unitPrice f
  push_cast
  linarith only [sq_nonneg (v E.x + 2*v y - 1)]

theorem local_bound (v : J → ℝ) :
    (v E.u-1/4)^2 + (v E.w-1/4)^2 + (v E.x-1/4)^2 +
    (v E.u+v E.w-2/3)^2 + (v E.u-1/3)^2 + (v E.w-1/3)^2 +
    3/2*(v E.x-unitPrice (deg c a E.k))^2 ≤ ∑ i, deficit c a v i := by
  have all := sum_le_sum_of_subset_of_nonneg (subset_univ {E.i,E.p,E.k})
    (f:=deficit c a v) (fun i _ _ => deficit_nn c a v i)
  rw [sum_insert (by simp [E.ip,E.ik]),sum_pair E.pk] at all
  apply le_trans _ all
  have tip := E.tip_cost v
  rw [E.toFrame.local_error v E.i,E.toFrame.local_error v E.p,E.hub,E.twin,E.three,E.two,
    sum_insert (by simp [E.uw,E.ux]),sum_pair E.wx,
    sum_insert (by simp [E.uw,E.ux]),sum_pair E.wx,sum_pair E.uw,sum_pair E.uw]
  unfold f unitPrice at *
  push_cast
  linarith only [tip,sq_nonneg (v E.u+v E.w+v E.x-3/4)]

private theorem algebra {u w x t l : ℝ} {P Q : Prop}
    (ht : 1/3 ≤ t) (hl : 0 ≤ l) (hl' : l ≤ 1/2)
    (hu : 0 < u → 2*u+w+(if P then x else 0) = 1)
    (hw : 0 < w → 2*w+u+(if Q then x else 0) = 1)
    (hx : 0 < x → 2*x+(if P then 0 else u)+(if Q then 0 else w)+l = 1) :
    1/24 ≤ (u-1/4)^2+(w-1/4)^2+(x-1/4)^2+
      (u+w-2/3)^2+(u-1/3)^2+(w-1/3)^2+3/2*(x-t)^2 := by
  have a := sq_nonneg (u-1/4)
  have b := sq_nonneg (w-1/4)
  have c := sq_nonneg (x-1/4)
  have d := sq_nonneg (u+w-2/3)
  have e := sq_nonneg (u-1/3)
  have f := sq_nonneg (w-1/3)
  have g := sq_nonneg (x-t)
  by_cases px : x ≤ 1/6
  · have lg : 1/36 ≤ (x-t)^2 := by nlinarith [sq_nonneg (t-x-1/6)]
    linarith
  by_cases pu : u ≤ 0
  · have big : 1/16 ≤ (u-1/4)^2 := by nlinarith [sq_nonneg u]
    linarith
  by_cases pw : w ≤ 0
  · have big : 1/16 ≤ (w-1/4)^2 := by nlinarith [sq_nonneg w]
    linarith
  specialize hu (not_le.mp pu)
  specialize hw (not_le.mp pw)
  specialize hx (by linarith)
  have mixed (eq : u-w=x ∨ w-u=x) : x^2 ≤ (u-1/4)^2+(w-1/4)^2+(u-1/3)^2+(w-1/3)^2 := by
    rcases eq with eq|eq <;> rw [←eq] <;>
      linarith only [sq_nonneg (u+w-1/2),sq_nonneg (u+w-2/3)]
  have save : 1/24 ≤ x^2+(x-t)^2 := by
    nlinarith [sq_nonneg (2*x-t),sq_nonneg (t-1/3)]
  split_ifs at hu hw hx
  · have bound : u+w ≤ 1/2 := by linarith
    have big : 1/36 ≤ (u+w-2/3)^2 := by nlinarith [sq_nonneg (u+w-1/2)]
    have more := sq_nonneg (u-w)
    linarith
  · linarith [mixed (.inr (by linarith))]
  · linarith [mixed (.inl (by linarith))]
  linarith

include E in
theorem cost (sol : Solves (entry c a) v) :
    1/24 ≤ ∑ i, deficit c a v i := by
  have ht : 1/3 ≤ unitPrice (deg c a E.k) := by
    rcases E.small with h|h <;> rw [h,unitPrice] <;> norm_num
  have le := E.tip_prefix sol
  exact (algebra ht le.1 le.2 (E.u_eq sol) (E.swap.u_eq sol) (E.x_eq sol)).trans (E.local_bound v)

end Fork

end Thin

end BlueSkies.CoverageScales.Triples
