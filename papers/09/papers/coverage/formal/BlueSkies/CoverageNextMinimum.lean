module
public import BlueSkies.CoverageNextMasks
public import Mathlib.Data.Fintype.Perm

/-! The fixed observation pattern always has an actual worst table, even
when interval lengths must be positive. Uniform miss budgets have a
maximum over words of their minimum over moves and allocations. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Pattern
open Finset Duality Laws
open scoped Classical

variable {R : Type} [Fintype R] {d : ℕ} [NeZero d]

instance : Fintype (Word R d) :=
  Fintype.ofEquiv ((R ≃ Fin (Fintype.card R)) × (R → Fin d))
    ⟨fun p => ⟨p.1,p.2⟩,fun W => (W.rank,W.mark),fun _ => rfl,fun _ => rfl⟩

theorem criterion {B : Table R d} {q : ℝ} (hq : q ≤ 1) :
    q ≤ B.optimum ↔ Attains B (fun _ _ => 1-q) := by
  rw [B.unrestricted.1]
  obtain ⟨⟨_,μ,hm,h⟩,hu⟩ := B.unrestricted.2
  refine ⟨fun b => ⟨μ,hm,fun r i hi => ?_⟩,?_⟩
  · simpa using b.trans (h r i hi)
  rintro ⟨ν,hn,g⟩
  exact hu (show B.possible q from ⟨hq,ν,hn,fun r i hi => by simpa using g r i hi⟩)

theorem minimum (hd : 3 ≤ d) (E : Mask R d) :
    ∃ B : Table R d, B.E = E ∧ B.Local ∧ (∀ r i, B.l r i < B.u r i) ∧
      (∀ C : Table R d, C.E = E → C.Local → B.optimum ≤ C.optimum) ∧
      IsLeast {L : ℝ | 0 ≤ L ∧ ∀ (e : Equiv.Perm (Fin d)) (W : Word R d),
        LP W (rotate E e) (fun _ _ => L)} (1-B.optimum) := by
  let Choice := Equiv.Perm (Fin d) × Word R d
  have nonempty : Nonempty Choice :=
    ⟨Equiv.refl _,⟨Fintype.equivFin R,fun _ => 0⟩⟩
  choose B hE hc hp h using fun p : Choice => witnessed hd E p.1 p.2
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun p => (B p).optimum) univ_nonempty
  have upper : (B a).optimum ≤ 1 := by
    rw [(B a).unrestricted.1]
    exact (B a).unrestricted.2.1.1
  have passes (e : Equiv.Perm (Fin d)) (W : Word R d) :
      LP W (rotate E e) (fun _ _ => 1-(B a).optimum) :=
    (h (e,W) _ (fun _ _ => sub_nonneg.mpr upper)).mp
      ((criterion upper).mp (ha (e,W) (mem_univ _)))
  refine ⟨B a,hE a,hc a,hp a,?_,⟨sub_nonneg.mpr upper,passes⟩,?_⟩
  · intro C hm hl
    exact (criterion upper).mpr ((universal hd (fun _ _ => sub_nonneg.mpr upper) false).mpr
      passes C hm hl (by simp))
  rintro L ⟨hl,hp'⟩
  have le : 1-L ≤ (B a).optimum := by
    apply (criterion (sub_le_self 1 hl)).mpr
    simp only [sub_sub_cancel]
    exact (h a (fun _ _ => L) (fun _ _ => hl)).mpr (hp' a.1 a.2)
  linarith

end BlueSkies.CoverageScales.Pattern
