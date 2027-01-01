module
public import BlueSkies.CoverageScalesBands

/-! Assemble actual tables. There are d anchors and d rows per level.
The width and the number of distinct levels are checked after truncation. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d w a M : ℕ} [NeZero d] {h : Fin M → ℝ}

def tails (a : ℕ) : Draw d M → Finset (Fin d) :=
  Sum.elim (fun i => {i}) (fun z => block a z.2)

def target (h : Fin M → ℝ) : Draw d M → Fin d → ℝ :=
  Sum.elim (fun _ _ => 0) (fun z => hard (h z.1) z.2)

theorem tails_row (sz : Size d w a) (hs : Scales h) (r : Draw d M) :
    Row w h (tails a r) (target h r) := by
  rcases r with i|⟨j,c⟩
  · exact anchor_row sz h i
  · exact hard_row sz hs j c

theorem tails_band (sz : Size d w a) (hs : Scales h) (r : Draw d M) :
    ∃ p, Realizes (tails a r) (target h r) p := by
  rcases r with i|⟨j,c⟩
  · exact realize_anchor sz.dim i
  · exact realize_hard sz hs j c

theorem tails_size (sz : Size d w a) (r : Draw d M) :
    (boundary (tails a r)).card ≤ (tails a r).card + 1 ∧
    ((boundary (tails a r)).card < d ∨ (tails a r).card = d) := by
  rcases r with i|⟨j,c⟩
  · change (boundary {i}).card ≤ ({i} : Finset (Fin d)).card + 1 ∧
        ((boundary {i}).card < d ∨ ({i} : Finset (Fin d)).card = d)
    rw [boundary_singleton sz.dim,card_singleton]
    exact ⟨le_rfl,.inl sz.dim⟩
  · simp only [tails,Sum.elim_inr,boundary_block sz,
      block_card (sz.bounds.1.trans sz.bounds.2.1)]
    exact ⟨sz.bounds.2.2,sz.shape.elim (fun g => .inl g.2) (fun g => .inr g.2)⟩

/-- There are no extra observed edges at either end of a truncated block. -/
theorem edges_exact {B : Table R d} {r : R} {J : Finset (Fin d)}
    (he : B.E r = boundary J) (hj : (boundary J).card ≤ J.card + 1 ∧
      ((boundary J).card < d ∨ J.card = d)) : B.edges r = J := by
  have sub : J ⊆ B.edges r := by
    intro i hi
    rw [B.edges_iff,he]
    exact in_boundary hi
  symm
  refine eq_of_subset_of_card_le sub ?_
  have bound := card_le_card (B.boundary_sub r)
  rw [he] at bound
  rcases hj.2 with lt|eq
  · by_cases hn : (B.edges r).Nonempty
    case neg => rw [not_nonempty_iff_eq_empty.mp hn,card_empty]; exact Nat.zero_le _
    have ne : B.edges r ≠ univ := by
      intro h
      rw [h,boundary_all,card_univ,Fintype.card_fin] at bound
      omega
    exact Nat.le_of_succ_le_succ ((boundary_growth hn ne).trans (bound.trans hj.1))
  · rw [eq]
    simpa using card_le_univ (B.edges r)

structure Example (a : ℕ) (h : Fin M → ℝ)
    {B : Table (Draw d M) d} (C : Cycle B) : Prop where
  mask : ∀ r, B.E r = boundary (tails a r)
  positive : ∀ r i, i ∈ B.E r → B.l r i < B.u r i
  edges : ∀ r, B.edges r = tails a r
  slacks : ∀ r i, i ∈ tails a r → C.slack r i = target h r i

theorem example_exists (sz : Size d w a) (hs : Scales h) :
    ∃ (B : Table (Draw d M) d) (C : Cycle B), Example a h C := by
  choose p hp using tails_band sz hs
  let B : Table (Draw d M) d :=
    ⟨fun r => boundary (tails a r),fun r => (p r).l,fun r => (p r).u,
      fun r i hi => ((hp r).positive i hi).le⟩
  have ed (r) : B.edges r = tails a r := edges_exact rfl (tails_size sz r)
  have fit : B.Local := by
    intro k
    obtain ⟨y,hy⟩ := deletion sz.dim k
    choose z hz using fun r => (hp r).fit k y hy
    exact ⟨z,y,hz⟩
  have eq (r i) (hi : i ∈ tails a r) : B.weight r i = base d - target h r i :=
    (hp r).weight i hi
  have bound (r i) (hi : i ∈ B.edges r) : B.weight r i ≤ base d := by
    rw [ed] at hi
    rw [eq r i hi]
    exact sub_le_self _ ((tails_row sz hs r).nn i hi)
  have att (i : Fin d) : ∃ r, i ∈ B.edges r ∧ B.weight r i = base d := by
    let r : Draw d M := .inl i
    have m : i ∈ tails a r := mem_singleton_self _
    refine ⟨r,by rwa [ed],?_⟩
    rw [eq r i m]
    exact sub_zero _
  let C : Cycle B := ⟨sz.dim,fit,fun _ => base d,(base_sum d).symm ▸ zero_lt_one,bound,att⟩
  refine ⟨B,C,fun _ => rfl,fun r => (hp r).positive,ed,?_⟩
  intro r i hi
  change (base d - B.weight r i) / (∑ _ : Fin d, base d) = _
  rw [base_sum,div_one,eq r i hi,sub_sub_cancel]

namespace Example
variable {B : Table (Draw d M) d} {C : Cycle B} (ex : Example a h C)
include ex

theorem width (sz : Size d w a) (hs : Scales h) (r : Draw d M) :
    (B.E r).card ≤ w := by
  rw [ex.mask]
  exact (tails_row sz hs r).width

theorem anchor_size (i : Fin d) : (B.E (.inl i)).card = 2 := by
  rw [ex.mask]
  exact boundary_singleton C.dim i

theorem block_level (sz : Size d w a) (hs : Scales h) (j : Fin M) (c : Fin d) :
    C.IsLevel (.inr (j,c)) (h j) := by
  unfold Cycle.IsLevel
  rw [ex.edges]
  refine ⟨?_,hs.pos j,hs.half j,?_,.inr ⟨c,start_mem sz.lower c,?_⟩⟩
  · change 2 ≤ (block a c).card
    rw [block_card (sz.bounds.1.trans sz.bounds.2.1)]
    exact sz.lower
  · intro i hi
    rw [ex.slacks _ _ hi]
    exact (hard_bounds sz.dim (hs.pos j) (hs.half j) c i).1
  · rw [ex.slacks _ _ (start_mem sz.lower c)]
    simp [target,hard]

theorem exact_count (sz : Size d w a) (hs : Scales h) : C.levels.card = M := by
  have e : C.levels = univ.image h := by
    ext t
    rw [C.mem_levels,mem_image]
    constructor
    · rintro ⟨r,hr⟩
      rcases r with i|⟨j,c⟩
      · have hc := hr.1
        rw [ex.edges] at hc
        simp [tails] at hc
      · exact ⟨j,mem_univ _,C.level_unique (ex.block_level sz hs j c) hr⟩
    · rintro ⟨j,_,rfl⟩
      exact ⟨.inr (j,0),ex.block_level sz hs j 0⟩
  rw [e,card_image_of_injective _ hs.sorted.injective,card_univ,Fintype.card_fin]

theorem price_lower (sz : Size d w a) (hs : Separated d h) {L : ℝ} (hl : B.Admits L) :
    rate d w a M ≤ L := by
  obtain ⟨X,inst,μ,z,y,hp⟩ := hl
  have hh := C.project_hall hp
  refine lower sz hs (fun x => C.project_mem (y x)) (C.anchor_tests hh) ?_
  intro j c
  let r : Draw d M := .inr (j,c)
  have he : B.edges r = block a c := ex.edges r
  have hu := hh r (block a c) he.ge
  rw [boundary_block sz c] at hu
  apply le_trans _ hu
  apply Laws.mono
  rintro x ⟨i,hi,hx⟩
  exact ⟨i,hi,by rw [ex.slacks r i hi]; exact hx⟩

theorem optimum (sz : Size d w a) (hs : Separated d h) :
    IsLeast {L | B.Admits L} (rate d w a M) := by
  have h := C.guarantee sz (ex.width sz hs.toScales)
  rw [ex.exact_count sz hs.toScales] at h
  exact ⟨h,fun _ hl => ex.price_lower sz hs hl⟩

end Example

/-- Every number of scales occurs on a locally compatible, infeasible
table of strictly positive lengths attaining the claimed optimum. -/
theorem sharp_tables (sz : Size d w a) (M : ℕ) :
    ∃ (B : Table (Draw d M) d) (C : Cycle B),
      B.Local ∧ ¬ B.Fit ∧ (∀ r i, i ∈ B.E r → B.l r i < B.u r i) ∧
      (∀ r, (B.E r).card ≤ w) ∧ C.levels.card = M ∧
      IsLeast {L | B.Admits L} (rate d w a M) := by
  obtain ⟨h,hs⟩ := separated_exists sz.dim M
  obtain ⟨B,C,ex⟩ := example_exists sz hs.toScales
  exact ⟨B,C,C.compat,C.infeasible,ex.positive,ex.width sz hs.toScales,
    ex.exact_count sz hs.toScales,ex.optimum sz hs⟩

theorem sharp_two (hd : 3 ≤ d) :
    ∃ B : Table (Draw d 0) d,
      B.Local ∧ ¬ B.Fit ∧ (∀ r i, i ∈ B.E r → B.l r i < B.u r i) ∧
      (∀ r, (B.E r).card = 2) ∧ IsLeast {L | B.Admits L} (1/(2*(d:ℝ))) := by
  obtain ⟨h,hs⟩ := separated_exists hd 0
  obtain ⟨B,C,ex⟩ := example_exists (full_size hd) hs.toScales
  refine ⟨B,C.compat,C.infeasible,ex.positive,?_,C.no_scale_optimum (ex.exact_count (full_size hd) hs.toScales)⟩
  rintro (i|⟨j,_⟩)
  · exact ex.anchor_size i
  · exact Fin.elim0 j

end BlueSkies.CoverageScales
