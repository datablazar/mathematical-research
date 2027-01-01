module
public import BlueSkies.CoverageNextForkCost

/-! The sharp odd-dimensional lower bound in the first interval after
pair matchings. All positive lengths, missing rows and low degrees are allowed. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin
variable {J : Type} [Fintype J] [LinearOrder J] {d m r : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ}

def degreeLoss (t : ℕ) := linear 1 t - f t

theorem degreeLoss_nn (t : ℕ) : 0 ≤ degreeLoss t := sub_nonneg.mpr (smooth 1 _).1

theorem degreeLoss_three : degreeLoss 3 = 1/12 := by norm_num [degreeLoss,linear,f]

theorem degreeLoss_bad (t : ℕ) (ht : ¬(t=1 ∨ t=2)) :
    degreeLoss t = 1/12 ∧ t=3 ∨ 1/6 ≤ degreeLoss t := by
  by_cases e : t=3
  · exact .inl ⟨by rw [e,degreeLoss_three],e⟩
  right
  rcases t.eq_zero_or_pos with h|h
  · norm_num [h,degreeLoss,linear,f]
  have large : (4:ℝ) ≤ t := by exact_mod_cast (show 4 ≤ t by omega)
  unfold degreeLoss linear f
  push_cast
  field_simp
  nlinarith

theorem oddLoss_small (hr : 3 ≤ r) : oddLoss r ≤ 1/16 := by
  have h : (2:ℝ)^3 ≤ 2^r := pow_le_pow_right₀ (by norm_num) hr
  unfold oddLoss
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2^3) h]

theorem Frame.bound (e : Frame c a) (hd : 4 ≤ d) (hr : r < d) (odd : ¬ Even r)
    (size : 2*Fintype.card J ≤ d+r) (sol : Solves (entry c a) v) :
    ∑ j, v j + oddLoss r ≤ F d 1 r := by
  have hn : 0 ≤ ∑ i, deficit c a v i := sum_nonneg fun i _ => deficit_nn c a v i
  have loss : 0 ≤ ∑ i, degreeLoss (deg c a i) := sum_nonneg fun _ _ => degreeLoss_nn _
  have eq : 2*(F d 1 r - ∑ j, v j) =
      ((d:ℝ)+r-2*(Fintype.card J:ℝ))/6 +
      (∑ i, degreeLoss (deg c a i)) + ∑ i, deficit c a v i := by
    unfold degreeLoss
    rw [deficit_sum c a sol,sum_sub_distrib,linear_sum c a 1 r]
    push_cast; ring
  have pos : 1 ≤ r := by rw [Nat.even_iff] at odd; omega
  have cap := oddLoss_le pos
  rcases size.eq_or_lt with size|size
  case inr =>
    have gap : 2*(Fintype.card J:ℝ)+1 ≤ d+r := by exact_mod_cast size
    linarith only [eq,gap,cap,hn,loss]
  have same : 2*(Fintype.card J:ℝ) = d+r := by exact_mod_cast size
  by_cases good : ∀ i, deg c a i = 1 ∨ deg c a i = 2
  · have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨E⟩ := e.arrows good
    exact E.bound hd hr size odd sol
  obtain ⟨i,hi⟩ := not_forall.mp good
  have total := single_le_sum (f:=fun j => degreeLoss (deg c a j))
    (fun j _ => degreeLoss_nn _) (mem_univ i)
  rcases degreeLoss_bad _ hi with ⟨val,three⟩|large
  case inr => linarith only [eq,same,cap,hn,total,large]
  by_cases small : ∀ p, p ≠ i → deg c a p = 1 ∨ deg c a p = 2
  case neg =>
    push Not at small
    obtain ⟨p,ne,u,w⟩ := small
    have lp : 1/12 ≤ degreeLoss (deg c a p) := by
      rcases degreeLoss_bad _ (not_or.mpr ⟨u,w⟩) with ⟨le,_⟩|le <;> linarith
    have both := sum_le_sum_of_subset_of_nonneg (subset_univ {p,i})
      (f:=fun j => degreeLoss (deg c a j)) (fun _ _ _ => degreeLoss_nn _)
    rw [sum_pair ne] at both
    linarith only [eq,same,cap,hn,both,lp,val]
  obtain ⟨E⟩ := e.fork three small
  have hr' : 3 ≤ r := by
    have lower (j : Fin d) : 1 ≤ deg c a j := by
      by_cases ji : j=i
      · rw [ji,three]; omega
      rcases small j ji with l|l <;> omega
    have lt := single_le_sum (f:=fun j => deg c a j-1)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [sum_tsub_distrib _ (fun j _ => lower j),deg_sum,size,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one,three] at lt
    rw [Nat.even_iff] at odd
    omega
  linarith only [eq,same,val,total,oddLoss_small hr',E.cost sol]

def oddQ (d r : ℕ) := 1-1/(2*(d:ℝ)-F d 1 r + oddLoss r)

theorem guarantee {R : Type} [Fintype R] {B : Table R d}
    (hd : 4 ≤ d) (hr : r < d) (size : 2*m=d+r) (odd : ¬ Even r)
    (count : Fintype.card R ≤ d+m) (hw : ∀ i, (B.E i).card ≤ 3) (hc : B.Local) :
    oddQ d r ≤ B.optimum := by
  rw [B.unrestricted.1,oddQ]
  have pos := add_pos (F_pos_den (q:=1) hr) (oddLoss_pos r)
  by_cases fit : B.Fit
  · exact Table.bound_Q (one_div_pos.mpr pos).le (Table.fit_admits fit (one_div_pos.mpr pos).le)
  obtain ⟨e,⟨C⟩⟩ := Table.cycle_exists (by omega) hc fit
  have width (i : R) : ((B.reorder e).E i).card ≤ 3 := by
    rw [B.reorder_width e]
    exact hw i
  obtain ⟨c,a,v,adj,hv,law⟩ := compress C hd width
  have sz : 2*Fintype.card (Index C) ≤ d+r := by have := rows_le C; omega
  have fr : Frame c a := by
    refine ⟨fun j h => ?_,adj⟩
    rcases adj j with he|he
    · exact succ_ne (by omega) _ (he.trans h.symm)
    exact succ_ne (by omega) _ (he.trans h)
  have le := fr.bound hd hr odd sz hv
  have den : 2*(d:ℝ)-F d 1 r + oddLoss r ≤ total d v := by unfold total; linarith
  exact (sub_le_sub_left (one_div_le_one_div_of_le pos den) 1).trans
    (Table.bound_Q (one_div_pos.mpr (total_pos hv)).le (B.unorder e law))

end Thin

end BlueSkies.CoverageScales.Triples
