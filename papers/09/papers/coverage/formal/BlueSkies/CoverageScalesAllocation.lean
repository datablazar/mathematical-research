module
public import BlueSkies.CoverageScalesCycle

/-! At most one conflict per row. Allocating it to a cheaper endpoint
is enough for all price vectors, hence enough for a common assignment law. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Cycle
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d] {B : Table R d} (C : Cycle B)
variable {x y : Fin d → ℝ} {r : R} {i k : Fin d}

theorem violation (hy : C.Draws x y) (hi : C.slack r i < x i) :
    B.u r (i+1) + y (i+1) < B.l r i + y i := by
  have e := (div_lt_iff₀ (show 0 < C.total from C.pos)).mp hi
  have h := hy i
  unfold Table.weight at e
  unfold diff at h
  linarith

theorem unique_hit (hx : x ∈ simplex (Fin d)) (hi : i ∈ B.edges r) (hk : k ∈ B.edges r)
    (pi : C.slack r i < x i) (pk : C.slack r k < x k) : i = k := by
  by_contra hne
  obtain ⟨y,hy⟩ := C.draw_exists hx
  obtain ⟨a,b⟩ := (B.edges_iff r i).mp hi
  obtain ⟨c,e⟩ := (B.edges_iff r k).mp hk
  have one := C.off_edge hx hy r i (k+1) a e (fun eq => hne (add_right_cancel eq.symm))
  have two := C.off_edge hx hy r k (i+1) c b (fun eq => hne (add_right_cancel eq))
  exact (C.violation hy pi).not_ge (one.trans ((C.violation hy pk).le.trans two))

theorem separation (hi : i ∈ B.edges r) (hk : k ∈ B.edges r) (hne : i ≠ k) :
    1 ≤ C.slack r i + C.slack r k := by
  by_contra! bad
  let t := (1 + C.slack r i - C.slack r k) / 2
  have pi : C.slack r i < t := by unfold t; linarith
  have pk : C.slack r k < 1-t := by unfold t; linarith
  have hx := convex_simplex _ (vertex_mem i) (vertex_mem k)
    ((C.nonneg r i hi).trans pi.le) ((C.nonneg r k hk).trans pk.le)
    (show t+(1-t) = 1 by ring)
  apply hne (C.unique_hit hx hi hk _ _)
  · simpa [vertex,hne.symm] using pi
  · simpa [vertex,hne] using pk

theorem fit_kept (hx : x ∈ simplex (Fin d)) (hy : C.Draws x y) (r : R)
    (keep : Fin d → Prop)
    (safe : ∀ i, i ∈ B.edges r → C.slack r i < x i → ¬ (keep i ∧ keep (i+1))) :
    ∃ z : ℝ, ∀ i, i ∈ B.E r → keep i → B.inside r i z y := by
  have pair (i) (hi : i ∈ B.E r ∧ keep i) (j) (hj : j ∈ B.E r ∧ keep j) :
      B.l r i + y i ≤ B.u r j + y j := by
    apply C.overlap hx hy r i j hi.1 hj.1
    rintro rfl
    exact le_of_not_gt fun h =>
      safe i ((B.edges_iff r i).mpr ⟨hi.1,hj.1⟩) h ⟨hi.2,hj.2⟩
  obtain ⟨z,hz⟩ := B.intersect r (fun i => i ∈ B.E r ∧ keep i) y pair
  exact ⟨z,fun i he hk => hz i ⟨he,hk⟩⟩

theorem affordable (hx : x ∈ simplex (Fin d)) (hy : C.Draws x y)
    (r : R) (q : Fin d → ℝ) (hq : ∀ k, 0 ≤ q k) :
    ∃ z : ℝ, ∀ t, 0 < t → t ≤ B.cost r q z y →
        Hit (expensive (B.edges r) q t) (C.slack r) x := by
  by_cases hit : Hit (B.edges r) (C.slack r) x
  case neg =>
    obtain ⟨z,hz⟩ := C.fit_kept hx hy r (fun _ => True)
      (fun i hi e _ => hit ⟨i,hi,e⟩)
    have zero : B.cost r q z y = 0 := by
      apply sum_eq_zero
      intro i _
      have h : ¬ B.miss r i z y := fun ⟨hi,bad⟩ => bad (hz i hi trivial)
      rw [no h,mul_zero]
    exact ⟨z,fun t ht he => (ht.not_ge (he.trans_eq zero)).elim⟩
  obtain ⟨i,hi,e⟩ := hit
  obtain ⟨k,hk,hmin⟩ : ∃ k, (k = i ∨ k = i+1) ∧ q k ≤ q i ∧ q k ≤ q (i+1) := by
    rcases le_total (q i) (q (i+1)) with h|h
    · exact ⟨i,Or.inl rfl,le_rfl,h⟩
    · exact ⟨i+1,Or.inr rfl,h,le_rfl⟩
  have safe (j) (hj : j ∈ B.edges r) (v : C.slack r j < x j) :
      ¬ (j ≠ k ∧ j+1 ≠ k) := by
    have eq := C.unique_hit hx hi hj e v
    subst j
    exact fun p => hk.elim (fun h => p.1 h.symm) (fun h => p.2 h.symm)
  obtain ⟨z,hz⟩ := C.fit_kept hx hy r (fun j => j ≠ k) safe
  refine ⟨z,fun t _ ht => ⟨i,mem_filter.mpr ⟨hi,?_⟩,e⟩⟩
  have h := ht.trans (B.omit_cost r q hq z y k hz)
  exact ⟨h.trans hmin.1,h.trans hmin.2⟩

variable [Fintype R] {X : Type} [Fintype X] {μ : Law X} {f : X → Fin d → ℝ} {L : ℝ}

/-- Construct a law of actual row and column parameters from all Hall
constraints. No assumption of independent columns or rows is needed. -/
theorem allocate (hl : 0 ≤ L) (hf : ∀ x, f x ∈ simplex (Fin d))
    (hh : ∀ r, Hall μ f (B.edges r) (C.slack r) L) : B.Admits L := by
  have : Nonempty R := C.exists_row
  choose y hy using fun x => C.draw_exists (hf x)
  apply B.assemble μ y
  intro r q hq
  choose z hz using fun x => C.affordable (hf x) (hy x) r q hq
  exact ⟨z,hall_price hl (hh r) hq hz⟩

end BlueSkies.CoverageScales.Cycle
