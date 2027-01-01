import Parameter
import Mathlib.Data.Fin.Tuple.Sort

/-! Undoing the ordering of the weights in Section 5. Each support
maximum is taken in the original coordinates. Sorting keeps all ties.
A positive least value below one excludes smaller values of any sign,
because the unreduced inequalities persist as the parameter rises. -/

open Finset
noncomputable section
namespace Division.Parameter
open First

variable {n : ℕ} {κ : Type*} {a : κ → Fin (n+1) → ℤ}

def reduced (a : κ → Fin (n+1) → ℤ) (ne : ∀ k, ∃ j, a k j ≠ 0) : Set ℝ :=
  {p | ∃ w : Fin (n+1) → ℝ, (∀ j, 0 < w j) ∧
    ∀ k, weighted (a k) w ≤ p * (support (a k)).sup' (First.nonempty (ne k)) w}

private theorem nonzero_perm (a : Fin (n+1) → ℤ) (σ : Equiv.Perm (Fin (n+1)))
    (ne : ∃ j, a j ≠ 0) : ∃ j, a (σ j) ≠ 0 := by
  obtain ⟨j,hj⟩ := ne
  exact ⟨σ.symm j,by simpa⟩

private theorem permute (a : Fin (n+1) → ℤ) (ne : ∃ j, a j ≠ 0)
    (σ : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → ℝ) :
    (support (a ∘ σ)).sup' (First.nonempty (nonzero_perm a σ ne)) (w ∘ σ) =
      (support a).sup' (First.nonempty ne) w := by
  apply le_antisymm
  · apply sup'_le
    intro j hj
    exact le_sup' (b := σ j) w
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
  · apply sup'_le
    intro j hj
    have h : σ.symm j ∈ support (a ∘ σ) := by simpa [support] using hj
    calc
      w j = (w ∘ σ) (σ.symm j) := by simp
      _ ≤ _ := le_sup' (w ∘ σ) h

theorem reduce_iff (ne : ∀ k, ∃ j, a k j ≠ 0) {p : ℝ} (hp : 0 < p) (h1 : p < 1) :
    p ∈ feasible a ↔ p ∈ reduced a ne := by
  have change_order (σ : Equiv.Perm (Fin (n+1))) (w : Fin (n+1) → ℝ)
      (pos : ∀ i, 0 < w i) (ord : Antitone (w ∘ σ)) (k : κ) :
      (∀ i, Admissible (reorder a σ k) i → Q (reorder a σ k) (w ∘ σ) i ≤ p) ↔
      weighted (a k) w ≤ p * (support (a k)).sup' (First.nonempty (ne k)) w := by
    have h := max_reduction (fun i => pos (σ i)) ord hp h1 (nonzero_perm (a k) σ (ne k))
    have wt : weighted (a k ∘ σ) (w ∘ σ) = weighted (a k) w :=
      Equiv.sum_comp σ (fun j => (a k j : ℝ) * w j)
    change (∀ i, Admissible (a k ∘ σ) i → Q (a k ∘ σ) (w ∘ σ) i ≤ p) ↔ _
    rw [← wt, ← permute (a k) (ne k) σ w]
    exact h
  constructor
  · rintro ⟨σ,v,ord,pos,h⟩
    let w := v ∘ σ.symm
    have eq : w ∘ σ = v := by ext i; simp [w]
    have pos' : ∀ j, 0 < w j := fun j => pos _
    refine ⟨w,pos',fun k => (change_order σ w pos' (by rwa [eq]) k).mp ?_⟩
    rw [eq]
    exact h k
  rintro ⟨w,pos,h⟩
  refine ⟨Tuple.sortDesc w,w ∘ Tuple.sortDesc w,Tuple.antitone_sortDesc w,fun j => pos _,?_⟩
  exact fun k => (change_order _ w pos (Tuple.antitone_sortDesc w) k).mpr (h k)

/-- A least value in (0,1) for the reduced problem is also the threshold
computed from all admissible positions and all orders. -/
theorem of_reduced_least [Fintype κ] [Nonempty κ] (ne : ∀ k, ∃ j, a k j ≠ 0)
    {t : ℝ} (hp : 0 < t) (h1 : t < 1) (least : IsLeast (reduced a ne) t) :
    tau a = t := by
  rw [threshold_inf]
  apply IsLeast.csInf_eq
  refine ⟨(reduce_iff ne hp h1).mpr least.1, ?_⟩
  rintro p ⟨σ,w,ord,pos,h⟩
  by_contra! hpt
  obtain ⟨s,hs,st⟩ := exists_between (max_lt hpt hp)
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
  have ps : p ≤ s := (le_max_left _ _).trans hs.le
  have hsf : s ∈ feasible a :=
    ⟨σ,w,ord,pos,fun k i hi => (h k i hi).trans ps⟩
  exact (not_le.mpr st) (least.2 ((reduce_iff ne hs0 (st.trans h1)).mp hsf))

end Division.Parameter
#print axioms Division.Parameter.reduce_iff
#print axioms Division.Parameter.of_reduced_least
