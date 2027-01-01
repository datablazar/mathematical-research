module
public import BlueSkies.CoverageNextInteger

/-! An explicit row-count lower bound with the sharp leading correction
for large multiplicities on an odd cycle. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} {J : Type} [Fintype J]


def low (d p k s : ℕ) := s / (k + (d:ℝ)^2/2)*b p^2 - scale p k s

def budget (d p k : ℕ) (c r : ℝ) :=
  d*(p:ℝ)*b p + (r-d*p)*b p^2 - diff p k*(r-d*p)/(k+c)*b p^2

theorem budget_mono (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Monotone (budget d p k c) := by
  intro x y h
  have he : diff p k ≤ k+c := by unfold diff;linarith [Nat.cast_nonneg (α:=ℝ) p]
  have hn := sub_nonneg.mpr ((div_le_one (by positivity)).mpr he)
  unfold budget
  simp only [div_eq_mul_inv] at hn ⊢
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hn) (sq_nonneg (b p))]

theorem at_rows (h : Band d p k s) :
    budget d p k ((d:ℝ)^2/2) (rows d p k s) = centre d p k s - low d p k s := by
  rw [budget,rows_eq h,add_sub_cancel_left,←mul_assoc (diff ..),←sq,diff_sq h.near,one_mul,
    low,sub_sub_eq_add_sub,centre_eq h]

theorem low_pos (h : Band d p k s) :
    0 < 2*(d:ℝ)-centre d p k s + low d p k s := by
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast h.positive
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := h.large;omega)
  have he : diff p k ≤ 1 := by
    rcases h.near with e|e <;> simp [diff,e]
  have hs : (s:ℝ) ≤ d := by exact_mod_cast (show s ≤ d by have := h.small; omega)
  have hb := b_pos p
  have small : b p ≤ 1/2 := by
    rw [b,div_le_iff₀ (by positivity)]
    linarith
  have hh : p*b p + b p^2 ≤ 1 := by nlinarith [b_eq p]
  have eu : diff p k*s ≤ d :=
    (mul_le_of_le_one_left (by positivity) he).trans hs
  unfold low
  linarith only [centre_eq h,mul_le_mul_of_nonneg_left hh hd.le,
    mul_le_mul_of_nonneg_right eu (sq_nonneg (b p)),hd,
    (by positivity : (0:ℝ) ≤ s / (k+(d:ℝ)^2/2) * b p^2)]

variable [NeZero d]

theorem mass_bound [LinearOrder J] (h : Band d p k s) (c a : J → Fin d)
    (adj : ∀ j, c j+1=a j ∨ a j+1=c j) {v : J → ℝ} (sol : Solves (entry c a) v)
    (size : Fintype.card J ≤ rows d p k s) :
    ∑ j, v j ≤ centre d p k s - low d p k s := by
  rw [←at_rows h]
  have hd : 0 < d := by have := h.large; omega
  refine le_trans (b:=budget d p k ((d:ℝ)^2/2) (Fintype.card J)) ?_
    (budget_mono d (by positivity) (by exact_mod_cast size))
  have lo := sum_bundles h.near (bundle c a) v (c:=(d:ℝ)^2/2) (by positivity)
  have mid := norm_bound h.large h.odd (fun i => wt (bundle c a) v i - p*b p)
  have eq := centered_energy c a adj sol p
  dsimp only at mid eq
  unfold budget
  linarith only [lo,mid,eq]

theorem guarantee {R : Type} [Fintype R] {B : Table R d}
    (h : Band d p k s) (count : Fintype.card R ≤ d+rows d p k s)
    (hw : ∀ i, (B.E i).card ≤ 3) (hc : B.Local) :
    1-1/(2*(d:ℝ)-centre d p k s + low d p k s) ≤ B.optimum := by
  rw [B.unrestricted.1]
  have pos := low_pos h
  by_cases fit : B.Fit
  · exact Table.bound_Q (one_div_pos.mpr pos).le (Table.fit_admits fit (one_div_pos.mpr pos).le)
  have hd := h.large
  obtain ⟨e,⟨C⟩⟩ := Table.cycle_exists (by omega) hc fit
  have width (i : R) : ((B.reorder e).E i).card ≤ 3 := by
    rw [B.reorder_width e]
    exact hw i
  obtain ⟨c,a,v,adj,hv,law⟩ := compress C hd width
  have le := mass_bound h c a adj hv (by have := rows_le C;omega)
  have den : 2*(d:ℝ)-centre d p k s + low d p k s ≤ total d v := by
    unfold total
    linarith only [le]
  exact (sub_le_sub_left (one_div_le_one_div_of_le pos den) 1).trans
    (Table.bound_Q (one_div_pos.mpr (total_pos hv)).le (B.unorder e law))


end BlueSkies.CoverageScales.Triples.OddCycle
