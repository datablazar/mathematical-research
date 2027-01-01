module
public import ExtraInterior
public import ExtraReverse
public import ExtraPrice
public import ExtraMass

/-! Recover the unique cost from the local orders. The path direction is
chosen by the first interior order, independently of the row markings. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ}

theorem path_total (hd : 5 ≤ d) (odd : ¬ Even d) (h : Near c a v)
    (s : Strip c a) : ∑ j, v j = target d := by
  obtain ⟨t,first⟩ := orient hd s h.toFrame (consistent h s)
  have direction (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < d) :
      prior c a (t.p i) (t.j i) (t.j (i+1)) := by
    induction i,lo using Nat.le_induction with
    | base => exact first
    | succ i lo ih => exact (consistent h t i lo hi).mp (ih (by omega))
  have paired (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < d) :
      prefixMass c a v (t.p i) (t.j i) = 0 ∧
      prefixMass c a v (t.p i) (t.j (i+1)) = v (t.j i) := by
    simpa only [direction i lo hi,↓reduceIte] using (interior h t i lo hi).2.2
  have last := (paired (d-2) (by omega) (by omega)).2
  rw [show d-2+1 = d-1 by omega] at last
  obtain ⟨wrap,start,finish⟩ := closing hd h t (paired 1 le_rfl (by omega)).1 last
  have simple (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < d) :
      2*v (t.j (i+1)) + v (t.j i) = 1 := by
    have step := adjacent_saving h t i lo hi
    rw [(paired i lo hi).2] at step
    by_cases endpt : i+1 = d-1
    · rw [endpt,finish,add_zero] at step
      rw [endpt]
      exact step
    rw [(paired (i+1) (by omega) (by omega)).1,add_zero] at step
    exact step
  rw [strip_sum hd h.toFrame t v]
  apply recurrence hd odd
  · have endpt : ((0:Fin d)-1).val = d-1 := by
      rw [Fin.val_sub,Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d),
        Nat.add_zero,Nat.mod_eq_of_lt (by omega : d-1 < d)]
    simpa only [Fin.val_zero,endpt,show d-1 ≠ 0 by omega,↓reduceIte] using wrap
  · intro i ne
    have lo : i.val ≠ 0 := by
      intro eq
      exact ne (Fin.ext (by rw [eq,Fin.val_zero]))
    simp only [Fin.val_sub_one_of_ne_zero ne,ite_eq_right lo]
    by_cases one : i.val = 1
    · simpa only [one,Nat.sub_self,↓reduceIte] using start
    rw [ite_eq_right (show i.val-1 ≠ 0 by omega)]
    simpa only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using
      simple (i.val-1) (by omega) (by omega)

end BlueSkies.CoverageScales.Triples.Extra
