module
public import BlueSkies.CoverageScalesMeasure

/-! An ordered list of marked positions controls a family of infeasible
sets. A position means a directed edge of the column cycle. Each legal move
charges at most one edge in any one row. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Pattern
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ}

/-- Observed or retained positions in each row. -/
abbrev Mask (R : Type) (d : ℕ) := R → Finset (Fin d)

def Both [NeZero d] (A : Mask R d) (r : R) (i : Fin d) :=
  i ∈ A r ∧ i+1 ∈ A r

abbrev Play (R : Type) (d : ℕ) := Fin d ⊕ ((Fin d × Fin d) ⊕ (R × Fin d))

/-- The order is encoded by the rank of each row, with arbitrary tie breaks.
A mark need not be present in the mask. -/
structure Word (R : Type) [Fintype R] (d : ℕ) where
  rank : R ≃ Fin (Fintype.card R)
  mark : R → Fin d

namespace Word
variable [Fintype R] (W : Word R d)

/-- The two positions in a pair are unordered. -/
def legal : Play R d → Prop :=
  Sum.elim (fun _ => True)
    (Sum.elim (fun p => p.1 < p.2) (fun p => W.mark p.1 ≠ p.2))

/-- If the move charges an edge, its two cells cannot both be retained. -/
def charges : Play R d → R → Fin d → Prop :=
  Sum.elim (fun k _ i => i=k)
    (Sum.elim (fun p r i => W.mark r=i ∧ (i=p.1 ∨ i=p.2))
      (fun p r i => (i=p.2 ∧ (W.mark r=i ∨ W.rank p.1 < W.rank r)) ∨
                   (i=W.mark p.1 ∧ W.mark r=i ∧ W.rank r < W.rank p.1)))

theorem single {z : Play R d} {r : R} {i k : Fin d}
    (hi : W.charges z r i) (hk : W.charges z r k) : i = k := by
  rcases z with a|⟨a,b⟩|⟨j,a⟩
  · exact hi.trans hk.symm
  · exact hi.1.symm.trans hk.1
  simp only [charges,Sum.elim_inr] at hi hk
  rcases hi with ⟨h1,h2|h2⟩|⟨h1,h2,h3⟩ <;>
    rcases hk with ⟨g1,g2|g2⟩|⟨g1,g2,g3⟩ <;>
    first | exact h1.trans g1.symm | exact h2.symm.trans g2 |
      exact (lt_asymm h2 g3).elim | exact (lt_asymm h3 g2).elim

variable [NeZero d] (A : Mask R d)

def low (r : R) (i : Fin d) := W.mark r = i ∧ Both A r i

/-- Either a marked edge at every position, or an available edge whose
other positions are all witnessed by earlier marked edges. -/
def obstruction :=
  (∀ i, ∃ r, W.low A r i) ∨
    ∃ j k, Both A j k ∧ ∀ i, i ≠ k → ∃ r, W.low A r i ∧ W.rank r < W.rank j

def safe := ∃ z : Play R d, W.legal z ∧ ∀ r i, W.charges z r i → ¬ Both A r i

theorem plays (h : ¬ W.obstruction A) : W.safe A := by
  obtain ⟨u,v⟩ := not_or.mp h
  push Not at u
  obtain ⟨k,hk⟩ := u
  by_cases hx : ∃ j, Both A j k
  case neg => exact ⟨.inl k,trivial,fun r i hi x =>
    hx ⟨r,(show i=k from hi) ▸ x⟩⟩
  let S := univ.filter fun j => Both A j k
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := hx
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨j,hj,maxj⟩ := exists_max_image S W.rank hs
  have e : ¬ (∀ i, i ≠ k → ∃ r, W.low A r i ∧ W.rank r < W.rank j) :=
    fun he => v ⟨j,k,(mem_filter.mp hj).2,he⟩
  push Not at e
  obtain ⟨i,hik,he⟩ := e
  by_cases hx : ∃ r, W.low A r i
  case neg =>
    rcases lt_or_gt_of_ne hik with h|h
    · refine ⟨.inr (.inl (i,k)),h,?_⟩
      intro r l hl hp
      simp only [charges,Sum.elim_inr,Sum.elim_inl] at hl
      rcases hl with ⟨h1,h2|h2⟩
      · exact hx ⟨r,h2 ▸ (show W.low A r l from ⟨h1,hp⟩)⟩
      · exact hk r (h2 ▸ (show W.low A r l from ⟨h1,hp⟩))
    · refine ⟨.inr (.inl (k,i)),h,?_⟩
      intro r l hl hp
      simp only [charges,Sum.elim_inr,Sum.elim_inl] at hl
      rcases hl with ⟨h1,h2|h2⟩
      · exact hk r (h2 ▸ (show W.low A r l from ⟨h1,hp⟩))
      · exact hx ⟨r,h2 ▸ (show W.low A r l from ⟨h1,hp⟩)⟩
  let T := univ.filter fun r => W.low A r i
  have ht : T.Nonempty := by
    obtain ⟨r,hr⟩ := hx
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,hr⟩⟩
  obtain ⟨s,hs,mins⟩ := exists_min_image T W.rank ht
  have hsi : W.low A s i := (mem_filter.mp hs).2
  have hjs := he s hsi
  refine ⟨.inr (.inr (s,k)),(show W.mark s ≠ k from hsi.1.symm ▸ hik),?_⟩
  intro r l hl hp
  simp only [charges,Sum.elim_inr,hsi.1] at hl
  rcases hl with ⟨rfl,h1|h1⟩|⟨rfl,h1,h2⟩
  · exact hk r ⟨h1,hp⟩
  · exact h1.not_ge ((maxj r (mem_filter.mpr ⟨mem_univ _,hp⟩)).trans hjs)
  · exact h2.not_ge (mins r (mem_filter.mpr ⟨mem_univ _,h1,hp⟩))

theorem safe_iff : W.safe A ↔ ¬ W.obstruction A := by
  refine ⟨?_,W.plays A⟩
  rintro ⟨z,hz,h⟩ e
  have bad (k : Fin d) (hk : ∀ r, ¬ W.low A r k) :
      ∃ j, Both A j k ∧ ∀ i, i ≠ k → ∃ r, W.low A r i ∧ W.rank r < W.rank j := by
    rcases e with g|⟨j,i,hj,g⟩
    · obtain ⟨r,f⟩ := g k
      exact (hk r f).elim
    by_cases f : k=i
    · exact f.symm ▸ (show ∃ j, Both A j i ∧
          ∀ u, u ≠ i → ∃ r, W.low A r u ∧ W.rank r < W.rank j from ⟨j,hj,g⟩)
    obtain ⟨r,hr,_⟩ := g k f
    exact (hk r hr).elim
  rcases z with k|⟨a,k⟩|⟨s,k⟩
  · obtain ⟨j,hj,_⟩ := bad k (fun r u => h r k rfl u.2)
    exact h j k rfl hj
  · obtain ⟨j,_,g⟩ := bad k (fun r u => h r k ⟨u.1,.inr rfl⟩ u.2)
    obtain ⟨r,hr,_⟩ := g a (ne_of_lt hz)
    exact h r a ⟨hr.1,.inl rfl⟩ hr.2
  · obtain ⟨j,hj,g⟩ := bad k (fun r u => h r k (.inl ⟨rfl,.inl u.1⟩) u.2)
    obtain ⟨r,hr,hlt⟩ := g (W.mark s) hz
    have js : W.rank j ≤ W.rank s := le_of_not_gt fun lt =>
      h j k (.inl ⟨rfl,.inr lt⟩) hj
    exact h r _ (.inr ⟨rfl,hr.1,hlt.trans_le js⟩) hr.2

end Word
end BlueSkies.CoverageScales.Pattern
