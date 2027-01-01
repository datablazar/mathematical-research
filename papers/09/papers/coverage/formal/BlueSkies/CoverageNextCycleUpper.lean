module
public import BlueSkies.CoverageNextOscillation

/-! A matching upper envelope for the optimal odd-cycle denominator.
The estimates include strictly positive interval lengths. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} [NeZero d] {J : Type} [Fintype J]


def high (d p k s : ℕ) := s / (k:ℝ)*b p^2 * (1+d/min (p:ℝ) k) - scale p k s

namespace Orbit
variable (S : Orbit d p k s)

local notation "δ" => delta (d:=d) (p:=p) (k:=k) (s:=s)

omit [NeZero d] in
theorem delta_sum (h : Band d p k s) : ∑ i, δ i = diff p k*s := by
  have eq : ∑ i : Fin d, (size p k s i:ℝ) = (rows d p k s:ℝ) := by
    exact_mod_cast size_sum h
  simp only [delta,sum_sub_distrib,eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    rows_eq h]
  ring

theorem shift_sum :
    (2*(p:ℝ)+1)*(∑ i, S.x i) + (∑ i, δ i*S.y i) = diff p k*s*b p := by
  have rep (i : Fin d) : p*S.y i + δ i*S.y i = δ i*b p - S.x i := by
    have e := S.shifted i
    unfold delta at *
    linarith only [e]
  have eq : ∑ i, S.y i = 2*∑ i, S.x i := by
    have shift : ∑ i, S.x (i-1) = ∑ i, S.x i :=
      Equiv.sum_comp (Equiv.subRight (1:Fin d)) S.x
    simp only [y,sum_add_distrib,shift,two_mul]
  have all := sum_congr (s₁:=univ) rfl (fun i _ => rep i)
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,delta_sum S.band,eq] at all
  linarith only [all]

theorem cost_eq :
    centre d p k s - (∑ i, S.T i) = b p*(∑ i, δ i*S.y i) - scale p k s := by
  have sub : ∑ i, S.x i = ∑ i, S.T i - d*(p*b p) := by
    simp only [x,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e := congrArg (fun r => b p*r) S.shift_sum
  have e' := congrArg (fun r => r*∑ i, S.x i) (b_eq p)
  linarith only [sub,e,e',centre_eq S.band]

theorem cost_bound : centre d p k s - (∑ i, S.T i) ≤ high d p k s := by
  have hs : s < d := by have := S.band.small;omega
  have seen : ∑ i : Fin d, (if i.val<s then (1:ℝ) else 0) = s := by
    rw [sum_boole]
    exact_mod_cast active_card hs
  have all := sum_le_sum (s:=univ) (fun i _ => S.local_bound i)
  rw [←sum_mul,seen] at all
  rw [S.cost_eq,high]
  apply sub_le_sub_right
  apply (mul_le_mul_of_nonneg_left all (b_pos p).le).trans_eq
  ring

theorem witness (S : Orbit d p k s) :
    ∃ B : Table S.Row d, B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧
      B.optimum ≤ 1-1/(2*(d:ℝ)-centre d p k s + high d p k s) := by
  have pos : 0 < 2*(d:ℝ)-∑ j, S.pricing.w j := by
    rw [S.price]
    have le := sum_le_sum (s:=univ) (fun i _ => S.upper i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    have hd : 0 < d := by have := S.band.large; omega
    linarith only [le,Nat.cast_pos (α:=ℝ) |>.mpr hd]
  obtain ⟨B,hc,hw,hp,hq⟩ := S.pricing.witness S.band.large pos
  refine ⟨B,hc,hw,hp,hq.trans (sub_le_sub_left (one_div_le_one_div_of_le pos ?_) 1)⟩
  rw [S.price]
  linarith only [S.cost_bound]

end Orbit

theorem upper (h : Band d p k s) :
    ∃ (R : Type) (_ : Fintype R) (B : Table R d),
      Fintype.card R = d+rows d p k s ∧ B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧
      B.optimum ≤ 1-1/(2*(d:ℝ)-centre d p k s + high d p k s) := by
  obtain ⟨S⟩ := has_orbit h
  obtain ⟨B,hc,hw,hp,hq⟩ := S.witness
  exact ⟨S.Row,inferInstance,B,by simp [Orbit.Row,S.jobs],hc,hw,hp,hq⟩


end BlueSkies.CoverageScales.Triples.OddCycle
