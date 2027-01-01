import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 5, the reduction to one inequality for a fixed generator.
Coordinates are labelled by Fin d, from 0 through d-1, in any chosen
nonincreasing order of weights. The differences are aⱼ = rⱼ − sⱼ.
The weights may tie. -/
open Finset
noncomputable section
namespace Division.First
variable {d : ℕ}

/-- All earlier differences are nonnegative. The current one is unrestricted. -/
def Admissible (a : Fin d → ℤ) (i : Fin d) : Prop := ∀ j < i, 0 ≤ a j

def Delta (a : Fin d → ℤ) (i : Fin d) : ℝ := ∑ j ∈ Iio i, (a j : ℝ)

def Q (a : Fin d → ℤ) (w : Fin d → ℝ) (i : Fin d) : ℝ :=
  Delta a i + ∑ j ∈ Ici i, (a j : ℝ) * (w j / w i)

def weighted (a : Fin d → ℤ) (w : Fin d → ℝ) : ℝ := ∑ j, (a j : ℝ)*w j

def support (a : Fin d → ℤ) : Finset (Fin d) := univ.filter (fun j => a j ≠ 0)

def FirstDiff (a : Fin d → ℤ) (h : Fin d) : Prop := a h ≠ 0 ∧ ∀ j < h, a j = 0

variable {a : Fin d → ℤ} {w : Fin d → ℝ} {p : ℝ} {h : Fin d}

theorem nonempty (ne : ∃ j, a j ≠ 0) : (support a).Nonempty := by
  obtain ⟨j,hj⟩ := ne
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩

def first (a : Fin d → ℤ) (ne : ∃ j, a j ≠ 0) : Fin d :=
  (support a).min' (nonempty ne)

theorem first_difference (ne : ∃ j, a j ≠ 0) : FirstDiff a (first a ne) := by
  refine ⟨(mem_filter.mp ((support a).min'_mem (nonempty ne))).2,?_⟩
  intro j hj
  by_contra bad
  exact (not_le.mpr hj) ((support a).min'_le j (mem_filter.mpr ⟨mem_univ _,bad⟩))

/-- In any chosen order with ties, the weight at the first nonzero
difference is the largest weight on the support. -/
theorem maximum_is_first (ord : Antitone w) (ne : ∃ j, a j ≠ 0) :
    (support a).sup' (nonempty ne) w = w (first a ne) := by
  apply le_antisymm
  · exact sup'_le _ _ (fun j hj => ord ((support a).min'_le j hj))
  · exact le_sup' w ((support a).min'_mem (nonempty ne))

/-- Exact gap between the weighted sum and the numerator at scale i. -/
theorem gap (hw : ∀ i, 0 < w i) (a : Fin d → ℤ) (i : Fin d) :
    weighted a w - Q a w i * w i = ∑ j ∈ Iio i, (a j : ℝ)*(w j - w i) := by
  have union : Iio i ∪ Ici i = (univ : Finset (Fin d)) := by
    ext j
    simp only [mem_union, mem_Iio, mem_Ici, mem_univ, iff_true]
    exact lt_or_ge j i
  have disj : Disjoint (Iio i) (Ici i) :=
    disjoint_left.mpr fun _ l r => (not_le.mpr (mem_Iio.mp l)) (mem_Ici.mp r)
  rw [weighted,← union,sum_union disj,Q,Delta,add_mul,sum_mul,sum_mul]
  simp only [mul_assoc,div_mul_cancel₀ _ (hw i).ne',mul_sub,sum_sub_distrib]
  ring

/-- The increment formula for Lᵢ = wᵢ(Qᵢ − p) at adjacent positions.
In Fin (d+1), i.castSucc and i.succ represent positions i and i+1. -/
theorem increment {a : Fin (d+1) → ℤ} {w : Fin (d+1) → ℝ}
    (hw : ∀ i, 0 < w i) (p : ℝ) (i : Fin d) :
    w i.succ * (Q a w i.succ - p) - w i.castSucc * (Q a w i.castSucc - p) =
    (p - Delta a i.succ) * (w i.castSucc - w i.succ) := by
  have sep : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
    rw [insert_Iio]
    ext j
    rw [mem_Iio,mem_Iic,Fin.le_castSucc_iff]
  have split (u : Fin (d+1)) :
      weighted a w - Q a w u * w u =
      (∑ j ∈ Iio u, (a j : ℝ)*w j) - Delta a u * w u := by
    rw [gap hw]
    simp only [mul_sub,sum_sub_distrib,Delta,sum_mul]
  have r := split i.succ
  have l := split i.castSucc
  have no : i.castSucc ∉ Iio i.castSucc := by simp
  rw [sep,sum_insert no] at r
  have e : Delta a i.succ = (a i.castSucc : ℝ) + Delta a i.castSucc := by
    rw [Delta,sep,sum_insert no,Delta]
  rw [e] at r ⊢
  linarith only [l,r]

/-- The first-difference test. The full list of inequalities is equivalent
to the single inequality at h. -/
theorem first_reduction (hw : ∀ i, 0 < w i) (ord : Antitone w)
    (hp : 0 < p) (h1 : p < 1) (hh : FirstDiff a h) :
    (∀ i, Admissible a i → Q a w i ≤ p) ↔ weighted a w ≤ p * w h := by
  constructor
  · intro all
    have ad : Admissible a h := fun j hj => (hh.2 j hj).symm.le
    have e := gap hw a h
    rw [sum_eq_zero (fun j hj => by rw [hh.2 j (mem_Iio.mp hj),Int.cast_zero,zero_mul])] at e
    rw [sub_eq_zero.mp e]
    exact mul_le_mul_of_nonneg_right (all h ad) (hw h).le
  intro bound i ad
  have pos (j : Fin d) (hj : j ∈ Iio i) : 0 ≤ (a j : ℝ)*(w j - w i) := by
    have l := mem_Iio.mp hj
    exact mul_nonneg (by exact_mod_cast ad j l) (sub_nonneg.mpr (ord l.le))
  have low : p * (w h - w i) ≤ ∑ j ∈ Iio i, (a j : ℝ)*(w j - w i) := by
    rcases le_or_gt i h with le | gt
    · exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (ord le))).trans
        (sum_nonneg pos)
    · have one : (1:ℤ) ≤ a h := by
        have n := ad h gt
        have b := hh.1
        omega
      have high : p ≤ (a h : ℝ) := h1.le.trans (by exact_mod_cast one)
      exact (mul_le_mul_of_nonneg_right high (sub_nonneg.mpr (ord gt.le))).trans
        (single_le_sum pos (mem_Iio.mpr gt))
  apply (mul_le_mul_iff_of_pos_right (hw i)).mp
  linarith only [gap hw a i,low,bound]

/-- In the ordered coordinates the test can equivalently be written with
the maximum over all differing coordinates, without supplying h. -/
theorem max_reduction (hw : ∀ i, 0 < w i) (ord : Antitone w)
    (hp : 0 < p) (h1 : p < 1) (ne : ∃ j, a j ≠ 0) :
    (∀ i, Admissible a i → Q a w i ≤ p) ↔
      weighted a w ≤ p * (support a).sup' (nonempty ne) w := by
  rw [maximum_is_first ord ne]
  exact first_reduction hw ord hp h1 (first_difference ne)

end Division.First
#print axioms Division.First.increment
#print axioms Division.First.first_reduction
#print axioms Division.First.max_reduction
