module
public import BlueSkies.CoverageNextProgramme

/-! Exact fixed-pattern extremum for unrestricted assignment laws, with
individual budgets. Reordering a column also reorders its target. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Pattern
open Finset Duality Laws
open scoped Classical

open MeasureTheory
variable {R : Type} [Fintype R] {d : ℕ} [NeZero d] {B : Table R d}
  {L : R → Fin d → ℝ} {W : Word R d} {E : Mask R d}

abbrev Targets (R : Type) (d : ℕ) := R → Fin d → ℝ

def Tries (B : Table R d) (L : Targets R d) :=
  ∃ (X : Type) (_ : Fintype X) (μ : Law X) (z : X → R → ℝ) (y : X → Fin d → ℝ),
    ∀ r i, prob μ (fun x => B.miss r i (z x r) (y x)) ≤ L r i

def Attains (B : Table R d) (L : Targets R d) :=
  ∃ μ : Measure (Table.Point R d), IsProbabilityMeasure μ ∧
    ∀ r i, i ∈ B.E r → 1 - L r i ≤ μ.real (B.cell r i)

omit [NeZero d] in
theorem trials (hL : ∀ r i, 0 ≤ L r i) : Attains B L ↔ Tries B L := by
  constructor
  · rintro ⟨μ,hμ,h⟩
    let f (z : Table.Point R d) (k : R × Fin d) : Bool := decide (z ∈ B.cell k.1 k.2)
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro k
      apply measurable_to_bool
      convert B.cell_measurable k.1 k.2 using 1
      ext z; simp [f]
    obtain ⟨p,u,hu⟩ := Probability.compress μ f hf
    refine ⟨_,inferInstance,p,fun k => (u k).1,fun k => (u k).2,fun r i => ?_⟩
    by_cases hi : i ∈ B.E r
    case neg => simpa [prob,Table.miss,hi,bit] using hL r i
    have e := hu (B.cell r i) (B.cell_measurable r i) (by
      intro x y he
      simpa [f] using congrFun he (r,i))
    have le := (h r i hi).trans_eq e
    have co := B.complement p (fun k => (u k).1) (fun k => (u k).2) r i hi
    change 1 - L r i ≤ prob p (fun k => B.inside r i ((u k).1 r) (u k).2) at le
    linarith
  · rintro ⟨J,fi,p,z,y,h⟩
    let u (j : J) : Table.Point R d := (z j,y j)
    refine ⟨Probability.mixture p u,Probability.mixture_prob p u,fun r i hi => ?_⟩
    rw [measureReal_def,Probability.mass p u (B.cell_measurable r i),
      ENNReal.toReal_ofReal (Laws.nonneg _ _)]
    change 1 - L r i ≤ prob p (fun k => B.inside r i (z k r) (y k))
    linarith [h r i,B.complement p z y r i hi]

omit [Fintype R] [NeZero d] in
theorem trials_iff : Tries B L ↔ Mixture B.E (Fits B) L := by
  constructor
  · rintro ⟨X,fi,μ,z,y,h⟩
    let A (x : X) (r : R) := (B.E r).filter fun i => B.inside r i (z x r) (y x)
    refine ⟨X,fi,μ,A,fun x r => filter_subset _ _,
      fun x => ⟨z x,y x,fun r i hi => (mem_filter.mp hi).2⟩,fun r i => ?_⟩
    exact (Laws.mono μ (fun x e =>
      ⟨e.1,fun he => e.2 (mem_filter.mpr ⟨e.1,he⟩)⟩)).trans (h r i)
  · rintro ⟨X,fi,μ,A,_,hc,h⟩
    choose z y hy using hc
    refine ⟨X,fi,μ,z,y,fun r i => ?_⟩
    exact (Laws.mono μ (fun x e => ⟨e.1,fun hi => e.2 (hy x r i hi)⟩)).trans (h r i)

omit [Fintype R] [NeZero d] in
theorem submixture {P Q : Mask R d → Prop} (h : ∀ A, A ≤ E → P A → Q A) :
    Mixture E P L → Mixture E Q L := by
  rintro ⟨X,fi,μ,A,sub,hc,hp⟩
  exact ⟨X,fi,μ,A,sub,fun x => h _ (sub x) (hc x),hp⟩

def rotate (E : Mask R d) (e : Equiv.Perm (Fin d)) : Mask R d :=
  fun r => (E r).image e.symm

def costs (L : Targets R d) (e : Equiv.Perm (Fin d)) : Targets R d :=
  fun r i => L r (e i)

omit [Fintype R] [NeZero d] in
theorem rotate_trials (e : Equiv.Perm (Fin d)) :
    Tries (B.reorder e) (costs L e) ↔ Tries B L := by
  constructor
  · rintro ⟨X,fi,μ,z,y,h⟩
    refine ⟨X,fi,μ,z,fun x i => y x (e.symm i),fun r i => ?_⟩
    have hp := h r (e.symm i)
    simp only [costs,Table.miss,Table.reorder_mem,e.apply_symm_apply] at hp
    simpa only [Table.miss,Table.inside,Table.reorder,e.apply_symm_apply] using hp
  · rintro ⟨X,fi,μ,z,y,h⟩
    refine ⟨X,fi,μ,z,fun x i => y x (e i),fun r i => ?_⟩
    simp only [Table.miss,Table.reorder_mem]
    exact h r (e i)

omit [Fintype R] [NeZero d] in
theorem unrotate (B : Table R d) (e : Equiv.Perm (Fin d)) :
    (B.reorder e.symm).reorder e = B := by
  have he : ((B.reorder e.symm).reorder e).E = B.E := by
    ext r i
    rw [Table.reorder_mem,Table.reorder_mem,e.symm_apply_apply]
  have hl : ((B.reorder e.symm).reorder e).l = B.l := by
    funext r i; simp [Table.reorder]
  have hu : ((B.reorder e.symm).reorder e).u = B.u := by
    funext r i; simp [Table.reorder]
  generalize (B.reorder e.symm).reorder e = C at *
  cases C
  cases B
  simp only [Table.mk.injEq]
  exact ⟨he,hl,hu⟩

/-- Every choice of word and column order is realised with positive
intervals by one table that works for all choices of targets at once. -/
theorem witnessed (hd : 3 ≤ d) (E : Mask R d) (e : Equiv.Perm (Fin d)) (W : Word R d) :
    ∃ B : Table R d, B.E = E ∧ B.Local ∧ (∀ r i, B.l r i < B.u r i) ∧
      ∀ L : Targets R d, (∀ r i, 0 ≤ L r i) →
        (Attains B L ↔ LP W (rotate E e) (costs L e)) := by
  obtain ⟨C,hE,hc,hp,he⟩ := realise W hd (rotate E e)
  let B := C.reorder e.symm
  have hb : B.reorder e = C := unrotate C e
  refine ⟨B,?_,C.reorder_local e.symm hc,fun r i => hp r (e.symm i),?_⟩
  · ext r i
    unfold B
    rw [Table.reorder_mem,hE]
    simp [rotate]
  intro L hL
  rw [trials hL,←rotate_trials e,hb,trials_iff,hE,programme hd]
  exact ⟨submixture (fun A hA => (he A hA).mp),submixture (fun A hA => (he A hA).mpr)⟩

/-- One finite programme per column order and ordered list of marks
decides which cell-wise targets hold uniformly for a fixed mask. -/
theorem universal (hd : 3 ≤ d) (hL : ∀ r i, 0 ≤ L r i) (strict : Bool) :
    (∀ B : Table R d, B.E = E → B.Local →
      (strict = true → ∀ r i, i ∈ E r → B.l r i < B.u r i) → Attains B L) ↔
      ∀ (e : Equiv.Perm (Fin d)) (W : Word R d), LP W (rotate E e) (costs L e) := by
  constructor
  · intro ht e W
    obtain ⟨B,hE,hc,hp,h⟩ := witnessed hd E e W
    exact (h L hL).mp (ht B hE hc (fun _ r i _ => hp r i))
  intro h B hE hc _
  obtain ⟨e,W,hf⟩ := dominated hd hc
  rw [trials hL,←rotate_trials e,trials_iff]
  apply submixture hf
  have e' : (B.reorder e).E = rotate E e := by rw [←hE]; rfl
  rw [e']
  exact sample hd (h e W)

end BlueSkies.CoverageScales.Pattern
