module
public import BlueSkies.CoverageNextWords
public import Mathlib.Data.Fin.Tuple.Sort

/-! Every locally compatible table, after a reordering of its columns,
covers every mask accepted by at least one move of a single ordered list. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Pattern
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d]

def Fits (B : Table R d) (A : Mask R d) :=
  ∃ (z : R → ℝ) (y : Fin d → ℝ), ∀ r i, i ∈ A r → B.inside r i (z r) y

def Supports (B : Table R d) (s : R → Fin d → ℝ) :=
  ∀ A : Mask R d, A ≤ B.E → ∀ x ∈ simplex (Fin d),
    (∀ r i, Both A r i → x i ≤ s r i) → Fits B A

theorem supported {B : Table R d} (C : Cycle B) : Supports B C.slack := by
  intro A hA x hx h
  obtain ⟨y,hy⟩ := C.draw_exists hx
  have e (r : R) : ∃ z, ∀ i, i ∈ A r → B.inside r i z y := by
    apply B.intersect
    intro i hi j hj
    refine C.overlap hx hy r i j (hA r hi) (hA r hj) ?_
    rintro rfl
    exact h r i ⟨hi,hj⟩
  choose z hz using e
  exact ⟨z,y,hz⟩

variable [Fintype R] {B : Table R d} {W : Word R d}

/-- The marked position is the only possible small slack in the row. -/
structure Ordered (B : Table R d) (W : Word R d) (s : R → Fin d → ℝ) (h : R → ℝ) : Prop where
  nn : ∀ r, 0 ≤ h r
  half : ∀ r, h r ≤ 1/2
  sorted : ∀ r t, W.rank r ≤ W.rank t → h r ≤ h t
  base : ∀ r i, Both B.E r i → h r ≤ s r i
  other : ∀ r i, Both B.E r i → W.mark r ≠ i → 1-h r ≤ s r i

theorem dominate {s : R → Fin d → ℝ} {h : R → ℝ} (hs : Supports B s)
    (ho : Ordered B W s h) {A : Mask R d} (hA : A ≤ B.E) (ha : W.safe A) :
    Fits B A := by
  obtain ⟨z,hz,hc⟩ := ha
  have keep (r : R) (i : Fin d) (e : Both A r i) : Both B.E r i := ⟨hA r e.1,hA r e.2⟩
  have nn (r : R) (i : Fin d) (e : Both A r i) :=
    (ho.nn r).trans (ho.base r i (keep r i e))
  rcases z with k|⟨a,k⟩|⟨t,k⟩
  · apply hs A hA _ (vertex_mem k)
    intro r i e
    have ne : k ≠ i := fun he => hc r i he.symm e
    simpa [vertex,ne] using nn r i e
  · let x := fun i => (1/2:ℝ) * vertex a i + (1/2:ℝ) * vertex k i
    have hmem : x ∈ simplex (Fin d) :=
      convex_simplex _ (vertex_mem a) (vertex_mem k)
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    apply hs A hA x hmem
    intro r i e
    by_cases hi : i=a ∨ i=k
    · have hm : W.mark r ≠ i := fun g => hc r i ⟨g,hi⟩ e
      have hs := ho.other r i (keep r i e) hm
      have ne : a ≠ k := ne_of_lt hz
      rcases hi with rfl|rfl <;> simp [x,vertex,ne,ne.symm] <;> linarith [ho.half r]
    simp only [not_or] at hi
    simpa [x,vertex,Ne.symm hi.1,Ne.symm hi.2] using nn r i e
  · let x := fun i => h t * vertex (W.mark t) i + (1-h t)*vertex k i
    have hmem : x ∈ simplex (Fin d) :=
      convex_simplex _ (vertex_mem (W.mark t)) (vertex_mem k)
        (ho.nn t) (show 0 ≤ 1-h t by linarith [ho.half t]) (by ring)
    have ne : W.mark t ≠ k := hz
    apply hs A hA x hmem
    intro r i e
    by_cases eq : i=k
    · subst i
      have hm : W.mark r ≠ k := fun g => hc r k (.inl ⟨rfl,.inl g⟩) e
      have le : W.rank r ≤ W.rank t := le_of_not_gt fun g => hc r k (.inl ⟨rfl,.inr g⟩) e
      simp [x,vertex,ne]
      linarith [ho.sorted r t le,ho.other r k (keep r k e) hm]
    by_cases hi : i=W.mark t
    · simp [x,vertex,hi,ne.symm]
      rw [←hi]
      by_cases hm : W.mark r = i
      · have le : W.rank t ≤ W.rank r := le_of_not_gt fun g => hc r i (.inr ⟨hi,hm,g⟩) e
        exact (ho.sorted t r le).trans (ho.base r i (keep r i e))
      linarith [ho.other r i (keep r i e) hm,ho.half r,ho.half t]
    simpa [x,vertex,Ne.symm hi,Ne.symm eq] using nn r i e

omit [Fintype R] in
theorem mark_row (C : Cycle B) (r : R) :
    ∃ (i : Fin d) (h : ℝ), 0 ≤ h ∧ h ≤ 1/2 ∧
      (∀ k, Both B.E r k → h ≤ C.slack r k) ∧
      (∀ k, Both B.E r k → i ≠ k → 1-h ≤ C.slack r k) := by
  by_cases he : (B.edges r).Nonempty
  case neg =>
    have no (k : Fin d) (e : Both B.E r k) : False := he ⟨k,(B.edges_iff r k).mpr e⟩
    exact ⟨0,0,le_rfl,by norm_num,fun i hi => (no i hi).elim,fun i hi => (no i hi).elim⟩
  obtain ⟨i,hi,minimal⟩ := exists_min_image (B.edges r) (C.slack r) he
  refine ⟨i,min (1/2) (C.slack r i),le_min (by norm_num) (C.nonneg r i hi),min_le_left _ _,
    fun k e => (min_le_right _ _).trans (minimal k ((B.edges_iff r k).mpr e)),?_⟩
  intro k e ne
  have hk := (B.edges_iff r k).mpr e
  have hsep := C.separation hi hk ne
  have hle := minimal k hk
  rcases min_choice (1/2) (C.slack r i) with h|h <;> rw [h] <;> linarith

omit [NeZero d] in
theorem ranks (h : R → ℝ) :
    ∃ f : R ≃ Fin (Fintype.card R), ∀ r t, f r ≤ f t → h r ≤ h t := by
  let e := Fintype.equivFin R
  let f := Tuple.sort (h ∘ e.symm)
  refine ⟨e.trans f.symm,fun r t hle => ?_⟩
  have t := Tuple.monotone_sort (h ∘ e.symm) (show f.symm (e r) ≤ f.symm (e t) from hle)
  simpa [Function.comp_def,f] using t

theorem dominated (hd : 3 ≤ d) (hc : B.Local) :
    ∃ (e : Equiv.Perm (Fin d)) (W : Word R d),
      ∀ A : Mask R d, A ≤ (B.reorder e).E → W.safe A → Fits (B.reorder e) A := by
  by_cases hfit : B.Fit
  · obtain ⟨z,y,h⟩ := hfit
    refine ⟨Equiv.refl _,⟨Fintype.equivFin R,fun _ => 0⟩,?_⟩
    rw [Table.reorder_id]
    exact fun A hA _ => ⟨z,y,fun r i hi => h r i (hA r hi)⟩
  obtain ⟨e,⟨C⟩⟩ := Table.cycle_exists hd hc hfit
  choose c h nn half lower other using mark_row C
  obtain ⟨f,hf⟩ := ranks h
  let W : Word R d := ⟨f,c⟩
  have ho : Ordered (B.reorder e) W C.slack h := ⟨nn,half,hf,lower,other⟩
  exact ⟨e,W,fun A hA => dominate (supported C) ho hA⟩

end BlueSkies.CoverageScales.Pattern
