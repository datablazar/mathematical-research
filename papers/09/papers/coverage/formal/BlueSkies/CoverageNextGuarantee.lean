module
public import BlueSkies.CoverageNextParity

/-! The finite triple-row guarantee for unrestricted joint laws and the
necessary parity and divisibility alternatives for attaining it. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d] {B : Table R d}

def floorQ (d q r : ℕ) := 1 - 1/(2*(d:ℝ)-F d q r)

omit [NeZero d] in
theorem F_pos_den {q r : ℕ} (hr : r < d) : 0 < 2*(d:ℝ)-F d q r := by
  have fn (n : ℕ) : f n ≤ 1 := by
    rw [f,div_le_iff₀ (by positivity)]
    linarith
  have le : (r:ℝ) < d := by exact_mod_cast hr
  have hn : 0 ≤ (r:ℝ) := by positivity
  unfold F
  linarith [mul_le_mul_of_nonneg_left (fn q) (sub_nonneg.mpr le.le),
    mul_le_mul_of_nonneg_left (fn (q+1)) hn]

theorem guarantee [Fintype R] {m q r : ℕ} (hd : 4 ≤ d) (hr : r < d) (size : 2*m = d*q+r)
    (count : Fintype.card R ≤ d+m) (hw : ∀ i, (B.E i).card ≤ 3) (hc : B.Local) :
    floorQ d q r ≤ B.optimum ∧
    (B.optimum = floorQ d q r → Even d ∨ q=0 ∨ r=0) := by
  rw [B.unrestricted.1]
  have pos := F_pos_den (q:=q) hr
  by_cases fit : B.Fit
  · have h : 1-0 ≤ B.Q := Table.bound_Q le_rfl (Table.fit_admits fit le_rfl)
    have better : floorQ d q r < B.Q := by unfold floorQ; linarith [one_div_pos.mpr pos]
    exact ⟨better.le,fun e => (better.ne' e).elim⟩
  obtain ⟨e,⟨C⟩⟩ := Table.cycle_exists (by omega) hc fit
  have width (i : R) : ((B.reorder e).E i).card ≤ 3 := by
    rw [B.reorder_width e]
    exact hw i
  obtain ⟨c,a,v,adj,hv,law⟩ := compress C hd width
  have sz : 2*Fintype.card (Index C) ≤ d*q+r := by have := rows_le C; omega
  obtain ⟨le,rigid⟩ := bound c a hv sz
  have achieved := Table.bound_Q (one_div_pos.mpr (total_pos hv)).le (B.unorder e law)
  have den : 2*(d:ℝ)-F d q r ≤ total d v := sub_le_sub_left le _
  refine ⟨(sub_le_sub_left (one_div_le_one_div_of_le pos den) 1).trans achieved,fun eq => ?_⟩
  have mass : ∑ j, v j = F d q r := by
    by_contra ne
    have hlt : 2*(d:ℝ)-F d q r < total d v := sub_lt_sub_left (lt_of_le_of_ne le ne) _
    have bad := one_div_lt_one_div_of_lt pos hlt
    unfold floorQ at eq
    linarith
  exact (rigid mass).elim fun hs rest => equality_only c a hd adj hr hs rest.1 rest.2

end BlueSkies.CoverageScales.Triples
