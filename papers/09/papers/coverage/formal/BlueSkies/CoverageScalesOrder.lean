module
public import BlueSkies.CoverageScalesWalk

/-! Extract a positive cycle and transfer finite assignment laws back
to the original order of the columns. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Table
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} (B : Table R d) (e : Equiv.Perm (Fin d))

def reorder : Table R d where
  E r := (B.E r).image e.symm
  l r i := B.l r (e i)
  u r i := B.u r (e i)
  ok := by
    intro r i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simpa using B.ok r j hj

theorem reorder_mem (r : R) (i : Fin d) :
    i ∈ (B.reorder e).E r ↔ e i ∈ B.E r := by
  simp [reorder,Equiv.symm_apply_eq]

theorem reorder_width (r : R) : ((B.reorder e).E r).card = (B.E r).card :=
  card_image_of_injective _ e.symm.injective

theorem reorder_local (hc : B.Local) : (B.reorder e).Local := by
  intro i
  obtain ⟨z,y,h⟩ := hc (e i)
  exact ⟨z,fun k => y (e k),fun r k hk he =>
    h r (e k) ((B.reorder_mem e r k).mp hk) (fun eq => he (e.injective eq))⟩

theorem unorder {L : ℝ} (ha : (B.reorder e).Admits L) : B.Admits L := by
  obtain ⟨I,inst,μ,z,y,h⟩ := ha
  refine ⟨I,inst,μ,z,fun x i => y x (e.symm i),fun r i => le_trans ?_ (h r (e.symm i))⟩
  apply Laws.mono
  intro x hx
  rw [miss,reorder_mem,e.apply_symm_apply]
  exact ⟨hx.1,by simpa only [inside,reorder,e.apply_symm_apply] using hx.2⟩

variable {B e} [Fintype R] [NeZero d] {p : ℕ → Fin d}

omit [NeZero d] in
theorem Trace.order (t : B.Trace d p) (hc : B.Local) :
    ∃ e : Equiv.Perm (Fin d), (∀ i, e i = p i.val) ∧ p d = p 0 := by
  let f (i : Fin d) := p i.val
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (t.no_short_return hc lt j.isLt.le (by omega) he).elim
    · exact Fin.ext eq
    · exact (t.no_short_return hc gt i.isLt.le (by omega) he.symm).elim
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  obtain ⟨i,hi⟩ := e.surjective (p d)
  have eq : p i.val = p d := hi
  have z : i.val = 0 := by
    by_contra ne
    exact t.no_short_return hc i.isLt le_rfl (by omega) eq
  rw [z] at eq
  exact ⟨e,fun _ => rfl,eq.symm⟩

theorem Trace.cycle (t : B.Trace d p) (hd : 3 ≤ d) (hc : B.Local)
    (he : ∀ i, e i = p i.val) (endpt : p d = p 0) : Nonempty (Cycle (B.reorder e)) := by
  let g (n : ℕ) := B.pot n (p n)
  let L (i : Fin d) := g (i.val+1) - g i.val
  have pos : 0 < ∑ i, L i := by
    have h := t.record d le_rfl 0 (by omega)
    unfold L
    rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i),sum_range_sub]
    unfold g
    rw [← endpt]
    exact sub_pos.mpr h
  have nxt (i : Fin d) : e (i+1) = p (i.val+1) := by
    rw [he,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < d by omega)]
    rcases lt_or_eq_of_le (show i.val+1 ≤ d by omega) with lt|eq
    · rw [Nat.mod_eq_of_lt lt]
    · rw [eq,Nat.mod_self,endpt]
  have pair (r : R) (i : Fin d) : i ∈ (B.reorder e).edges r ↔
      p i.val ∈ B.E r ∧ p (i.val+1) ∈ B.E r := by
    rw [edges_iff,reorder_mem,reorder_mem,nxt,he]
  have wt (r : R) (i : Fin d) : (B.reorder e).weight r i =
      B.l r (p i.val) - B.u r (p (i.val+1)) := by
    change B.l r (e i) - B.u r (e (i+1)) = _
    rw [nxt,he]
  refine ⟨⟨hd,B.reorder_local e hc,L,pos,?_,?_⟩⟩
  · intro r i hi
    obtain ⟨a,b⟩ := (pair r i).mp hi
    have h : g i.val + (B.l r (p i.val) - B.u r (p (i.val+1))) ≤ g (i.val+1) :=
      B.step_bound (B.pot i.val) r _ _ a b
    rw [wt]
    exact le_sub_iff_add_le'.mpr h
  · intro i
    obtain ⟨r,a,b,h⟩ := t.edge i.val i.isLt
    refine ⟨r,(pair r i).mpr ⟨a,b⟩,?_⟩
    rw [wt]
    unfold L g
    rw [h,add_sub_cancel_left]

/-- A locally compatible infeasible table has a positive Hamiltonian
cycle of attained row bounds after permuting the columns. -/
theorem cycle_exists (hd : 3 ≤ d) (hc : B.Local) (hb : ¬ B.Fit) :
    ∃ e : Equiv.Perm (Fin d), Nonempty (Cycle (B.reorder e)) := by
  obtain ⟨p,t⟩ := B.trace_exists hd hb
  obtain ⟨e,he,hp⟩ := t.order hc
  exact ⟨e,t.cycle hd hc he hp⟩

end BlueSkies.CoverageScales.Table
