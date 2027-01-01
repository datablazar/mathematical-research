module
public import BlueSkies.CoverageNextChain

/-! On an odd cycle, alternating the incident sums determines every
edge total. A single identity controls both sides of the approximation. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} [NeZero d] {J : Type} [Fintype J]


theorem shade_pair (hd : 4 ≤ d) (odd : ¬ Even d) (g i : Fin d) :
    shade (g-1) i + shade (g-1) (i-1) = if i=g then 2 else 0 := by
  by_cases h : i=g
  · subst i
    have neg : (-(1:Fin d)).val = d-1 := by
      have e : (1:Fin d).val = 1 := by rw [Fin.val_one',Nat.mod_eq_of_lt];omega
      rw [Fin.val_neg,e]
      split
      · rename_i h
        rw [h,Fin.val_zero] at e
        contradiction
      rfl
    rw [ite_eq_left rfl,shade,shade,show g-(g-1)-1=0 by abel,sub_self,zero_sub,neg]
    rw [Nat.even_iff] at odd
    norm_num [show (d-1)%2=0 by omega]
  rw [ite_eq_right h,add_comm]
  simpa only [sub_add_cancel] using opposite hd (show i-1 ≠ g-1 by simpa using h)

theorem alternate (hd : 4 ≤ d) (odd : ¬ Even d) (x : Fin d → ℝ) (g : Fin d) :
    ∑ i, shade g i * (x i + x (i-1)) = 2*x g := by
  have shift : ∑ i, shade g i * x (i-1) =
      ∑ i, shade g (i+1) * x i := by
    conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight (1:Fin d))
      (fun i => shade g i * x (i-1))]
    simp
  have t (i : Fin d) : shade g i + shade g (i+1) =
      if i=g then 2 else 0 := by
    simpa only [add_sub_cancel_right,add_comm (shade g (i+1)),add_left_inj]
      using shade_pair hd odd (g+1) (i+1)
  simp only [mul_add,sum_add_distrib]
  rw [shift,←sum_add_distrib]
  simp [←add_mul,t]

theorem norm_bound (hd : 4 ≤ d) (odd : ¬ Even d) (x : Fin d → ℝ) :
    (∑ i, x i^2)/((d:ℝ)^2/2) ≤ (∑ i, (x i+x (i-1))^2)/2 := by
  have each (g : Fin d) : (2*x g)^2 ≤ (d:ℝ) * ∑ i, (x i+x (i-1))^2 := by
    rw [←alternate hd odd x g]
    have e (i : Fin d) : shade g i ^ 2 = 1 := by unfold shade;split <;> norm_num
    have eq : ∑ i, shade g i ^2 = (d:ℝ) := by simp [e]
    exact (sum_mul_sq_le_sq_mul_sq univ (shade g) (fun i => x i + x (i-1))).trans_eq
      (by rw [eq])
  have h := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [mul_pow,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [h]


end BlueSkies.CoverageScales.Triples.OddCycle
