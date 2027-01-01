module
public import BlueSkies.CoverageScalesDimension
public import BlueSkies.Probability

/-! The finite and unrestricted laws give exactly the same coverage values
for every finite table. Apply the dimension results to genuine joint laws. -/

@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales

open MeasureTheory Set Laws
open scoped Classical

variable {R : Type} [Fintype R] {d w a : ℕ}

namespace Table

abbrev Point (R : Type) (d : ℕ) := (R → ℝ) × (Fin d → ℝ)

def cell (B : Table R d) (r : R) (i : Fin d) : Set (Point R d) :=
  {z | B.inside r i (z.1 r) z.2}

lemma cell_measurable (B : Table R d) (r : R) (i : Fin d) : MeasurableSet (B.cell r i) := by
  have hc : Continuous (fun z : Point R d => z.1 r - z.2 i) := by fun_prop
  exact hc.measurable measurableSet_Icc

def possible (B : Table R d) (q : ℝ) :=
  q ≤ 1 ∧ ∃ μ : Measure (Point R d), IsProbabilityMeasure μ ∧
    ∀ r i, i ∈ B.E r → q ≤ μ.real (B.cell r i)

def optimum (B : Table R d) := sSup {q | B.possible q}

theorem atomic (B : Table R d) (q : ℝ) : B.possible q ↔ B.Covers q := by
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨μ,hμ,h⟩
    let f (z : Point R d) (k : R × Fin d) : Bool := decide (z ∈ B.cell k.1 k.2)
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro k
      apply measurable_to_bool
      convert B.cell_measurable k.1 k.2 using 1
      ext z; simp [f]
    obtain ⟨p,u,hu⟩ := Probability.compress μ f hf
    refine ⟨_,inferInstance,p,fun k => (u k).1,fun k => (u k).2,fun r i hi => ?_⟩
    have e := hu (B.cell r i) (B.cell_measurable r i) (by
      intro x y he
      simpa [f] using congrFun he (r,i))
    exact (h r i hi).trans e.le
  · rintro ⟨J,fi,p,z,y,h⟩
    let u : J → Point R d := fun j => (z j,y j)
    refine ⟨Probability.mixture p u,Probability.mixture_prob p u,fun r i hi => ?_⟩
    rw [measureReal_def,Probability.mass p u (B.cell_measurable r i),
      ENNReal.toReal_ofReal (Laws.nonneg _ _)]
    exact h r i hi

theorem unrestricted [NeZero d] (B : Table R d) :
    B.optimum = B.Q ∧ IsGreatest {q | B.possible q} B.Q := by
  simp only [optimum,B.atomic]
  exact ⟨rfl,B.coverage_max⟩

end Table

variable [NeZero d]

def jointValues (d w : ℕ) [NeZero d] (positive : Bool) (accept : ℕ → Prop) : Set ℝ :=
  {q | ∃ (R : Type) (_ : Fintype R) (B : Table R d), B.Local ∧
    (∀ r, (B.E r).card ≤ w) ∧ (positive = true → ∀ r i, i ∈ B.E r → B.l r i < B.u r i) ∧
    accept B.levelCount ∧ B.optimum = q}

lemma joint_eq (positive : Bool) (accept : ℕ → Prop) :
    jointValues d w positive accept = values d w positive accept := by
  simp only [jointValues,values,fun (B : Table _ d) => B.unrestricted.1]

theorem joint_finite (sz : Size d w a) (M : ℕ) (positive : Bool) :
    IsLeast (jointValues d w positive (fun n => n=M)) (1-rate d w a M) := by
  rw [joint_eq]
  exact finite_minimum sz M positive

theorem joint_two (hd : 3 ≤ d) (positive : Bool) :
    IsLeast (jointValues d 2 positive (fun _ => True)) (1-1/(2*(d:ℝ))) := by
  rw [joint_eq]
  exact two_minimum hd positive

theorem joint_strict (hd : 3 ≤ d) (hw : 3 ≤ w) (hwd : w ≤ d) (positive : Bool) :
    ∀ q ∈ jointValues d w positive (fun _ => True), 1 - dimensionRate d w < q := by
  rw [joint_eq]
  exact dimension_strict hd hw hwd positive

theorem joint_infimum (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d) (positive : Bool) :
    IsGLB (jointValues d w positive (fun _ => True)) (1-dimensionRate d w) := by
  rw [joint_eq]
  exact dimension_infimum hd hw hwd positive

end BlueSkies.CoverageScales
