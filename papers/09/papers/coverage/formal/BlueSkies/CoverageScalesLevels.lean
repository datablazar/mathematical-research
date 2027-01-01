module
public import BlueSkies.CoverageScalesProjection

/-! Extract the sorted list of distinct levels from the actual observed
intervals. The no-scale case also covers row width two. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d w a M : ℕ} [NeZero d] {B : Table R d}

theorem zero_rate (d w a : ℕ) : rate d w a 0 = 1/(2*(d:ℝ)) := by
  simp [rate,T,Z,H,D,mul_comm]

omit [NeZero d] in
theorem full_size (hd : 3 ≤ d) : Size d d d := ⟨hd,by omega,.inr ⟨rfl,rfl⟩⟩

omit [NeZero d] in
theorem full_width (B : Table R d) (r : R) : (B.E r).card ≤ d := by
  simpa only [Fintype.card_fin] using card_le_univ (B.E r)

namespace Cycle
variable (C : Cycle B)

def IsLevel (r : R) (t : ℝ) : Prop :=
  2 ≤ (B.edges r).card ∧ 0 < t ∧ t ≤ 1/2 ∧
  (∀ i ∈ B.edges r, t ≤ C.slack r i) ∧
  (t = 1/2 ∨ ∃ i ∈ B.edges r, t = C.slack r i)

theorem level_exists (r : R) (hc : 2 ≤ (B.edges r).card)
    (hp : ∀ i ∈ B.edges r, 0 < C.slack r i) :
    ∃ t, C.IsLevel r t := by
  obtain ⟨i,hi,hm⟩ := exists_min_image _ (C.slack r) (card_pos.mp (by omega : 0 < (B.edges r).card))
  rcases le_total (1/2) (C.slack r i) with he|he
  · exact ⟨1/2,hc,by norm_num,le_rfl,fun k hk => he.trans (hm k hk),.inl rfl⟩
  · exact ⟨C.slack r i,hc,hp i hi,he,hm,.inr ⟨i,hi,rfl⟩⟩

theorem level_unique {r : R} {t u : ℝ} (ht : C.IsLevel r t) (hu : C.IsLevel r u) : t = u := by
  have le {x y : ℝ} (hx : C.IsLevel r x) (hy : C.IsLevel r y) : x ≤ y := by
    rcases hy.2.2.2.2 with e|⟨i,hi,e⟩
    · exact hx.2.2.1.trans_eq e.symm
    · exact (hx.2.2.2.1 i hi).trans_eq e.symm
  exact le_antisymm (le ht hu) (le hu ht)

variable [Fintype R]

def levels : Finset ℝ :=
  (insert (1/2) (univ.image fun z : R × Fin d => C.slack z.1 z.2)).filter
    fun t => ∃ r, C.IsLevel r t

theorem mem_levels (t : ℝ) : t ∈ C.levels ↔ ∃ r, C.IsLevel r t := by
  refine ⟨fun h => (mem_filter.mp h).2,?_⟩
  rintro ⟨r,e⟩
  refine mem_filter.mpr ⟨?_,r,e⟩
  rcases e.2.2.2.2 with ht|⟨i,_,ht⟩
  · exact mem_insert.mpr (.inl ht)
  · exact mem_insert.mpr (.inr (mem_image.mpr ⟨(r,i),mem_univ _,ht.symm⟩))

def listLevels : Fin C.levels.card → ℝ := C.levels.orderEmbOfFin rfl

theorem list_scales : Scales C.listLevels := by
  have h (i : Fin C.levels.card) : ∃ r, C.IsLevel r (C.listLevels i) :=
    (C.mem_levels _).mp (C.levels.orderEmbOfFin_mem rfl i)
  refine ⟨?_,?_,(C.levels.orderEmbOfFin rfl).strictMono⟩
  · intro i
    obtain ⟨_,a⟩ := h i
    exact a.2.1
  · intro i
    obtain ⟨_,a⟩ := h i
    exact a.2.2.1

theorem row (r : R) (hw : (B.E r).card ≤ w) :
    Row w C.listLevels (B.edges r) (C.slack r) := by
  refine ⟨(card_le_card (B.boundary_sub r)).trans hw,C.nonneg r,
    fun i hi k hk => C.separation hi hk,?_⟩
  intro hc hp
  obtain ⟨t,ht⟩ := C.level_exists r hc hp
  have e : t ∈ Set.range C.listLevels := by
    rw [listLevels,range_orderEmbOfFin]
    exact (C.mem_levels t).mpr ⟨r,ht⟩
  obtain ⟨i,rfl⟩ := e
  exact ⟨i,ht.2.2.2⟩

/-- The finite-scale upper bound on miss probability for the actual
table. No choice of a list of thresholds remains in the hypotheses. -/
theorem guarantee (sz : Size d w a) (hw : ∀ r, (B.E r).card ≤ w) :
    B.Admits (rate d w a C.levels.card) :=
  C.allocate (div_pos (T_pos sz.lower) (D_pos sz _)).le (draw_mem C.list_scales)
    (fun r => all_tests sz C.list_scales (C.row r (hw r)))

theorem no_scale (hc : C.levels.card = 0) : B.Admits (1/(2*(d:ℝ))) := by
  have h := C.guarantee (full_size C.dim) (full_width B)
  rwa [hc,zero_rate] at h

theorem width_two (hw : ∀ r, (B.E r).card ≤ 2) : C.levels.card = 0 := by
  by_contra! bad
  obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
  obtain ⟨r,h⟩ := (C.mem_levels t).mp ht
  have bound := (card_le_card (B.boundary_sub r)).trans (hw r)
  by_cases he : B.edges r = univ
  · rw [he,boundary_all,card_univ,Fintype.card_fin] at bound
    exact (not_lt_of_ge bound) C.dim
  have hc := h.1
  have := boundary_growth (card_pos.mp (by omega : 0 < (B.edges r).card)) he
  omega

omit [Fintype R] in
theorem anchor_tests {X : Type} [Fintype X] {μ : Law X} {f : X → Fin d → ℝ} {L : ℝ}
    (hh : ∀ r, Hall μ f (B.edges r) (C.slack r) L) (i : Fin d) :
    prob μ (fun x => 0 < f x i) ≤ L*2 := by
  obtain ⟨r,hi,e⟩ := C.anchor i
  have h := hh r {i} (singleton_subset_iff.mpr hi)
  simpa [Hit,e,boundary_singleton C.dim] using h

omit [Fintype R] in
include C in
theorem unavoidable {L : ℝ} (h : B.Admits L) : 1/(2*(d:ℝ)) ≤ L := by
  obtain ⟨I,inst,μ,z,y,h⟩ := h
  obtain ⟨g,hg⟩ := separated_exists C.dim 0
  rw [← zero_rate d d d]
  exact lower (full_size C.dim) hg (fun x => C.project_mem (y x))
    (C.anchor_tests (C.project_hall h)) (fun j => Fin.elim0 j)

theorem no_scale_optimum (hc : C.levels.card = 0) :
    IsLeast {L | B.Admits L} (1/(2*(d:ℝ))) :=
  ⟨C.no_scale hc,fun _ h => C.unavoidable h⟩

end Cycle
end BlueSkies.CoverageScales
