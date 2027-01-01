module
public import ExtraBase

/-! If the savings are within one hundredth of the linear bound, all rows
are present, the only degrees are two and three, and no fork is possible. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

theorem gain_pos (d : ℕ) : 0 < gain d := by
  unfold gain power
  positivity

theorem gain_le {d : ℕ} (hd : 5 ≤ d) : gain d ≤ 1/100 := by
  have h : power d ≤ (1/2:ℝ)^4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 4 ≤ d-1)
  have hp : 0 < power d := by unfold power; positivity
  rw [gain,div_le_iff₀ (by positivity)]
  linarith only [h]

theorem F_two (d : ℕ) : F d 2 2 = (d:ℝ)/3 + 1/12 := by
  norm_num [F,f]
  ring

theorem target_eq (d : ℕ) : target d = F d 2 2 - gain d := by
  rw [target,F_two]

theorem denominator_pos {d : ℕ} (hd : 5 ≤ d) : 0 < 2*(d:ℝ)-target d := by
  rw [target_eq,sub_sub_eq_add_sub,add_sub_right_comm]
  exact add_pos (F_pos_den (q:=2) (by omega : 2 < d)) (gain_pos d)

theorem gain_five : gain 5 = 1/100 := by norm_num [gain,power]
theorem value_five : value 5 = 363/413 := by norm_num [value,target,gain_five]

/-- The smallest positive loss outside the two allowed integer degrees is
attained at degree four. This is the loss before division by two. -/
theorem degree_gap (t : ℕ) (h : ¬(t = 2 ∨ t = 3)) : 1/30 ≤ linear 2 t - f t := by
  by_cases h0 : t = 0
  · norm_num [h0,linear,f]
  by_cases h1 : t = 1
  · norm_num [h1,linear,f]
  have ht : (4:ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
  unfold linear f
  push_cast
  field_simp
  linarith only [ht,sq_nonneg ((t:ℝ)-4)]

variable {J : Type} [Fintype J] {d : ℕ} {c a : J → Fin d} {v : J → ℝ}

/-- The square of the error on a single incidence cannot exceed the entire
sum of positional deficits. -/
private theorem incidence_le (c a : J → Fin d) (v : J → ℝ) (j : J) :
    (v j-unitPrice (deg c a (c j)))^2 ≤ ∑ i, deficit c a v i := by
  have first : (v j-unitPrice (deg c a (c j)))^2 ≤
      err c v (c j) (unitPrice (deg c a (c j))) := by
    unfold err
    simpa only [↓reduceIte] using single_le_sum
      (f:=fun k => if c k=c j then (v k-unitPrice (deg c a (c j)))^2 else 0)
      (fun k _ => by split; exact sq_nonneg _; exact le_rfl) (mem_univ j)
  have last := single_le_sum (f:=deficit c a v)
    (fun i _ => deficit_nn c a v i) (mem_univ (c j))
  exact first.trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
    ((le_add_of_nonneg_right (err_nn _ _ _ _)).trans last))

variable [LinearOrder J] [NeZero d]

/-- A would-be improvement must use the full budget and have a positive
complementary solution. A fork would already cost more than the allowance. -/
theorem near_of_gap (e : Frame c a) (size : Fintype.card J ≤ d+1)
    (sol : Solves (entry c a) v) (gap : F d 2 2 - ∑ j, v j < 1/100) :
    Fintype.card J = d+1 ∧ Near c a v ∧ ¬ Nonempty (Fork c a) := by
  let loss (i : Fin d) := linear 2 (deg c a i) - f (deg c a i)
  have ln (i : Fin d) : 0 ≤ loss i := sub_nonneg.mpr (smooth 2 _).1
  have ln' : 0 ≤ ∑ i, loss i := sum_nonneg fun i _ => ln i
  have dn : 0 ≤ ∑ i, deficit c a v i := sum_nonneg fun i _ => deficit_nn c a v i
  have balance : 2*(F d 2 2 - ∑ j, v j) =
      ((d:ℝ)+1-Fintype.card J)/6 + (∑ i, loss i) + ∑ i, deficit c a v i := by
    unfold loss
    rw [deficit_sum c a sol,sum_sub_distrib,linear_sum c a 2 2]
    push_cast
    ring
  have full : Fintype.card J = d+1 := by
    by_contra ne
    have cut : (Fintype.card J:ℝ) ≤ d := by
      exact_mod_cast (show Fintype.card J ≤ d by omega)
    linarith only [balance,gap,ln',dn,cut]
  rw [full,Nat.cast_add,Nat.cast_one] at balance
  have small : ∑ i, deficit c a v i < 1/50 := by linarith only [balance,gap,ln']
  have bal (i : Fin d) : deg c a i = 2 ∨ deg c a i = 3 := by
    by_contra h
    have big : 1/30 ≤ ∑ i, loss i :=
      (degree_gap _ h).trans (single_le_sum (f:=loss) (fun j _ => ln j) (mem_univ i))
    linarith only [balance,gap,dn,big]
  have pos (j : J) : 0 < v j := by
    refine (sol j).1.lt_of_ne ?_
    intro zero
    have h := (incidence_le c a v j).trans_lt small
    rcases bal (c j) with he|he <;> norm_num [←zero,he,unitPrice] at h
  refine ⟨full,⟨e,sol,bal,small,pos⟩,?_⟩
  rintro ⟨fork⟩
  linarith only [fork.cost sol,small]

end BlueSkies.CoverageScales.Triples.Extra
