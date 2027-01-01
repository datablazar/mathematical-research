module
public import ExtraNear
public import ExtraShape
public import ExtraPath

/-! For odd d ≥ 5, at most 2d+1 rows, and at most three cells per row,
the coverage guarantee is sharp. The attaining table has positive lengths. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

variable {d : ℕ} [NeZero d]

/-- Any larger savings would force a strip. Its own recurrence would
then give the proposed bound exactly. -/
theorem mass_bound {J : Type} [Fintype J] [LinearOrder J]
    {c a : J → Fin d} {v : J → ℝ} (hd : 5 ≤ d) (odd : ¬ Even d)
    (e : Frame c a) (size : Fintype.card J ≤ d+1) (sol : Solves (entry c a) v) :
    ∑ j, v j ≤ target d := by
  by_contra! better
  have gap : F d 2 2 - ∑ j, v j < 1/100 := by
    rw [target_eq] at better
    linarith only [gain_le hd,better]
  obtain ⟨full,h,nf⟩ := near_of_gap e size sol gap
  obtain ⟨s⟩ := shape hd odd e full h.balanced nf
  exact better.ne' (path_total hd odd h s)

/-- The lower bound permits fewer rows and zero lengths. It applies to
the optimum over unrestricted joint probability laws. -/
theorem guarantee {R : Type} [Fintype R] {B : Table R d}
    (hd : 5 ≤ d) (odd : ¬ Even d) (count : Fintype.card R ≤ 2*d+1)
    (hw : ∀ i, (B.E i).card ≤ 3) (hc : B.Local) :
    value d ≤ B.optimum := by
  rw [B.unrestricted.1,value]
  have pos := denominator_pos hd
  by_cases fit : B.Fit
  · exact Table.bound_Q (one_div_pos.mpr pos).le (Table.fit_admits fit (one_div_pos.mpr pos).le)
  obtain ⟨perm,⟨C⟩⟩ := Table.cycle_exists (by omega) hc fit
  have width (i : R) : ((B.reorder perm).E i).card ≤ 3 := by
    rw [B.reorder_width perm]
    exact hw i
  obtain ⟨c,a,v,adj,sol,law⟩ := compress C (by omega) width
  have size : Fintype.card (Index C) ≤ d+1 := by have := rows_le C; omega
  have frame : Frame c a := by
    refine ⟨fun j h => ?_,adj⟩
    rcases adj j with he|he
    · exact succ_ne (by omega) _ (he.trans h.symm)
    exact succ_ne (by omega) _ (he.trans h)
  have den : 2*(d:ℝ)-target d ≤ total d v :=
    sub_le_sub_left (mass_bound hd odd frame size sol) _
  exact (sub_le_sub_left (one_div_le_one_div_of_le pos den) 1).trans
    (Table.bound_Q (one_div_pos.mpr (total_pos sol)).le (B.unorder perm law))

/-- The same value is attained with the full row budget and with a
strictly positive length at every cell. -/
theorem sharp (hd : 5 ≤ d) (odd : ¬ Even d) :
    ∃ (R : Type) (_ : Fintype R) (B : Table R d),
      Fintype.card R = 2*d+1 ∧ B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum = value d := by
  obtain ⟨R,inst,B,size,hc,hw,hp,hi⟩ := upper hd odd
  exact ⟨R,inst,B,size,hc,hw,hp,hi.antisymm (guarantee hd odd size.le hw hc)⟩

/-- The correction is the largest nonnegative increase of the denominator
that is valid for every admissible table. The baseline denominator is positive,
so taking the reciprocal reverses the comparison of any two such denominators. -/
theorem correction (hd : 5 ≤ d) (odd : ¬ Even d) :
    IsGreatest {g : ℝ | 0 ≤ g ∧
      ∀ {R : Type} [Fintype R] (B : Table R d), Fintype.card R ≤ 2*d+1 →
        (∀ i, (B.E i).card ≤ 3) → B.Local →
        1-1/(2*(d:ℝ)-F d 2 2+g) ≤ B.optimum} (gain d) := by
  have den : 0 < 2*(d:ℝ)-F d 2 2 := F_pos_den (by omega)
  have eq : value d = 1-1/(2*(d:ℝ)-F d 2 2+gain d) := by
    rw [value,target_eq,sub_sub_eq_add_sub,add_sub_right_comm]
  constructor
  · refine ⟨(gain_pos d).le,?_⟩
    intro R inst B count hw hc
    rw [←eq]
    exact guarantee hd odd count hw hc
  rintro g ⟨_,valid⟩
  obtain ⟨R,inst,B,size,hc,hw,_,best⟩ := sharp hd odd
  have le := valid B size.le hw hc
  rw [best,eq] at le
  by_contra! larger
  have strict : 2*(d:ℝ)-F d 2 2+gain d < 2*(d:ℝ)-F d 2 2+g := by
    linarith only [larger]
  have inv := one_div_lt_one_div_of_lt (add_pos den (gain_pos d)) strict
  linarith only [le,inv]

/-- Five columns and up to eleven rows. The exact lower bound and a
matching eleven-row witness are part of the same statement. -/
theorem five :
    (∀ {R : Type} [Fintype R] (B : Table R 5), Fintype.card R ≤ 11 →
      (∀ i, (B.E i).card ≤ 3) → B.Local → 363/413 ≤ B.optimum) ∧
    (∃ (R : Type) (_ : Fintype R) (B : Table R 5),
      Fintype.card R = 11 ∧ B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum = 363/413) := by
  rw [←value_five]
  have odd : ¬ Even 5 := by norm_num [Nat.even_iff]
  constructor
  · intro R inst B size hw hc
    exact guarantee (d:=5) le_rfl odd size hw hc
  exact sharp (d:=5) le_rfl odd

end BlueSkies.CoverageScales.Triples.Extra
