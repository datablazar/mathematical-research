module
public import ExtraBase

/-! Exact price of the directed cycle with one doubled edge. The recurrence
uses only the group totals, so it also applies to a strip in the lower bound. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws
open scoped Classical

variable {d : ℕ} [NeZero d]

/-- The deviation from one third changes sign and halves on each simple edge. -/
theorem deviation (T : Fin d → ℝ)
    (steps : ∀ i, i ≠ 0 → 2*T i + T (i-1) = 1) (i : Fin d) :
    T i - 1/3 = (-(1/2:ℝ))^i.val * (T 0 - 1/3) := by
  obtain ⟨n,hn⟩ := i
  induction n with
  | zero => simp
  | succ n ih =>
    let j : Fin d := ⟨n+1,hn⟩
    have ne : j ≠ 0 := Fin.ne_of_val_ne (by simp [j])
    have prev : j-1 = (⟨n,by omega⟩ : Fin d) :=
      Fin.ext (Fin.val_sub_one_of_ne_zero ne)
    have h := steps j ne
    rw [prev] at h
    change T j - 1/3 = (-(1/2:ℝ))^(n+1) * (T 0 - 1/3)
    rw [pow_succ]
    linarith only [h,ih (by omega)]

/-- Solve the wrap-around equation, then sum the cyclic recurrence.
Only the doubled edge contributes an extra term to the sum. -/
theorem recurrence (hd : 5 ≤ d) (odd : ¬ Even d) (T : Fin d → ℝ)
    (start : 3*T 0 + 2*T (0-1) = 2)
    (steps : ∀ i, i ≠ 0 → 2*T i + T (i-1) = 1) :
    ∑ i, T i = target d := by
  have even : Even (d-1) := by rw [Nat.even_iff] at odd ⊢; omega
  have last : ((0:Fin d)-1).val = d-1 := by
    rw [Fin.val_sub,Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d),
      Nat.add_zero,Nat.mod_eq_of_lt (by omega : d-1 < d)]
  have wrap := deviation T steps (0-1)
  rw [last,even.neg_pow,←power] at wrap
  have hp : 0 < power d := by unfold power; positivity
  have first : T 0 = 1/3 + 1/(9+6*power d) := by
    rw [add_comm (1/3:ℝ),←sub_eq_iff_eq_add,eq_div_iff (by positivity)]
    linarith only [start,wrap]
  have local_eq (i : Fin d) :
      2*T i + T (i-1) = 1 + if i=0 then T 0/2 else 0 := by
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl]
      linarith only [start]
    rw [ite_eq_right hi,add_zero,steps i hi]
  have shift : ∑ i, T (i-1) = ∑ i, T i :=
    Equiv.sum_comp (Equiv.subRight (1:Fin d)) T
  have all := sum_congr (s₁:=univ) rfl (fun i _ => local_eq i)
  rw [sum_add_distrib,←mul_sum,shift,sum_add_distrib] at all
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,↓reduceIte] at all
  have total : ∑ i, T i = (d:ℝ)/3 + T 0/6 := by linarith only [all]
  rw [total,first,target,gain]
  field_simp
  ring

/-- The existing pricing construction uses this recurrence at multiplicities
two, one, ..., one, with the doubled group at index zero. -/
theorem price (S : OddCycle.Orbit d 1 2 1) :
    ∑ j, S.pricing.w j = target d := by
  have hd : 5 ≤ d := by
    have h := S.band.odd
    rw [Nat.even_iff] at h
    have := S.band.large
    omega
  rw [S.price]
  refine recurrence hd S.band.odd S.T ?_ ?_
  · have e := S.equation 0
    norm_num [OddCycle.size] at e
    rw [zero_sub]
    linarith only [e]
  intro i hi
  have h : ¬ i.val < 1 := by
    intro h
    exact hi (Fin.ext (by rw [Fin.val_zero]; omega))
  have e := S.equation i
  simp [OddCycle.size,h] at e
  linarith only [e]

/-- Attainment from above with exactly 2d+1 rows and positive lengths. -/
theorem upper (hd : 5 ≤ d) (odd : ¬ Even d) :
    ∃ (R : Type) (_ : Fintype R) (B : Table R d),
      Fintype.card R = 2*d+1 ∧ B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum ≤ value d := by
  have band : OddCycle.Band d 1 2 1 :=
    ⟨by omega,odd,by decide,by decide,Or.inl rfl,by decide,by omega⟩
  obtain ⟨S⟩ := OddCycle.has_orbit band
  have pos : 0 < 2*(d:ℝ)-∑ j, S.pricing.w j := by
    rw [S.price]
    have le := sum_le_sum (s:=univ) (fun i _ => S.upper i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
    linarith only [le,Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < d by omega)]
  obtain ⟨B,hc,hw,hp,hq⟩ := S.pricing.witness band.large pos
  rw [price S] at hq
  refine ⟨S.Row,inferInstance,B,?_,hc,hw,hp,hq⟩
  simp [OddCycle.Orbit.Row,S.jobs,OddCycle.rows]
  omega

end BlueSkies.CoverageScales.Triples.Extra
