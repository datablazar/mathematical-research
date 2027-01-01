module
public import BlueSkies.Coverage
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-! From arbitrary joint probability laws on the real parameters to
finite pattern mixtures and back. This finishes the coverage theorem. -/

@[expose] public section
noncomputable section
namespace BlueSkies.Probability
open MeasureTheory Set Intervals Slacks Geometry Labels Laws Patterns Coverage
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω] {I : Type} [Fintype I]

def mixture (p : Law I) (u : I → Ω) : Measure Ω :=
  Measure.sum fun i => ENNReal.ofReal (p.p i) • Measure.dirac (u i)

theorem mass (p : Law I) (u : I → Ω) {s : Set Ω} (hs : MeasurableSet s) :
    mixture p u s = ENNReal.ofReal (Laws.prob p (fun i => u i ∈ s)) := by
  rw [mixture,Measure.sum_apply _ hs,tsum_fintype,Laws.prob,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (p.ok.1 i) (Laws.nn _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_apply,Measure.dirac_apply' _ hs]
  by_cases h : u i ∈ s <;> simp [bit,h]

theorem mixture_prob (p : Law I) (u : I → Ω) : IsProbabilityMeasure (mixture p u) := by
  rw [isProbabilityMeasure_iff,mass _ _ MeasurableSet.univ]
  simp [Laws.prob,bit,p.ok.2]

/-- Averaging a function of a finite measurable label. -/
theorem labels [MeasurableSpace I] [MeasurableSingletonClass I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → I) (hf : Measurable f) (g : I → ℝ) :
    ∑ i, μ.real (f ⁻¹' {i}) * g i = ∫ x, g (f x) ∂μ := by
  have h (i) : μ.real (f ⁻¹' {i}) * g i =
      ∫ x, (f ⁻¹' {i}).indicator (fun _ => g i) x ∂μ := by
    rw [integral_indicator_const _ (hf (measurableSet_singleton i)),smul_eq_mul]
  simp_rw [h]
  rw [← integral_finsetSum _ (fun i _ =>
    (integrable_const _).indicator (hf (measurableSet_singleton i)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Set.indicator,Finset.sum_ite_eq]

theorem compress [MeasurableSpace I] [MeasurableSingletonClass I] [Nonempty Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → I) (hf : Measurable f) :
    ∃ p : Law I, ∃ u : I → Ω, ∀ s : Set Ω, MeasurableSet s →
      (∀ x y, f x = f y → (x ∈ s ↔ y ∈ s)) →
      μ.real s = Laws.prob p (fun i => u i ∈ s) := by
  let w (i : I) := μ.real (f ⁻¹' {i})
  have he : (∑ i, w i) = 1 := by
    simpa [w] using labels μ f hf (fun _ => 1)
  let p : Law I := ⟨w,fun _ => measureReal_nonneg,he⟩
  let u := Function.invFun f
  refine ⟨p,u,fun s hs h => ?_⟩
  rw [Laws.prob]
  change μ.real s = ∑ i, μ.real (f ⁻¹' {i}) * bit (u i ∈ s)
  rw [labels μ f hf (fun i => bit (u i ∈ s)),←integral_indicator_one hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have eq : f (u (f x)) = f x := Function.invFun_eq ⟨x,rfl⟩
  simp only [bit,Set.indicator,h _ _ eq,Pi.one_apply]

variable {R : Type} [Fintype R]
abbrev Assignment (R : Type) := (R → ℝ) × Vec
def hit (B : Bands R) (r : R) (i : Col) : Set (Assignment R) :=
  {z | Inside B r i (z.1 r) z.2}

theorem hit_measurable (B : Bands R) (r : R) (i : Col) : MeasurableSet (hit B r i) := by
  have hc : Continuous (fun z : Assignment R => z.1 r - z.2 i) := by fun_prop
  exact hc.measurable measurableSet_Icc

def possible (E : Mask R) (B : Bands R) (q : ℝ) :=
  ∃ μ : Measure (Assignment R), IsProbabilityMeasure μ ∧
    ∀ r i, E r i → q ≤ μ.real (hit B r i)

theorem atomic {E : Mask R} {B : Bands R} {q : ℝ} :
    possible E B q ↔ Covered E B (1-q) := by
  constructor
  · rintro ⟨μ,hμ,h⟩
    let f (z : Assignment R) (k : R × Col) : Bool := decide (z ∈ hit B k.1 k.2)
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro k
      apply measurable_to_bool
      convert hit_measurable B k.1 k.2 using 1
      ext z; simp [f]
    obtain ⟨p,u,hu⟩ := compress μ f hf
    refine ⟨_,inferInstance,p,fun k => (u k).1,fun k => (u k).2,fun r i hi => ?_⟩
    have e := hu (hit B r i)ᶜ (hit_measurable B r i).compl (by
      intro x y he
      have h' := congrFun he (r,i)
      apply not_congr; simpa [f] using h')
    rw [probReal_compl_eq_one_sub (hit_measurable B r i)] at e
    exact e.ge.trans (sub_le_sub le_rfl (h r i hi))
  · rintro ⟨J,fi,p,x,y,h⟩
    let u : J → Assignment R := fun j => (x j,y j)
    let μ := mixture p u
    have hμ : IsProbabilityMeasure μ := mixture_prob p u
    refine ⟨μ,hμ,fun r i hi => ?_⟩
    have hs := hit_measurable B r i
    have e : μ.real (hit B r i)ᶜ = Laws.prob p (fun j => ¬ Inside B r i (x j r) (y j)) := by
      rw [measureReal_def,show μ = mixture p u from rfl,mass p u hs.compl,
          ENNReal.toReal_ofReal (Laws.nonneg _ _)]
      rfl
    rw [probReal_compl_eq_one_sub hs] at e
    linarith [h r i hi]

/-- n = r−7 in the last line. The recurrence starts with 2,2,3. -/
def target (r : ℕ) : ℝ :=
  if r < 3 then 1 else if r = 3 then 5/6 else if r ≤ 5 then 7/9 else
  if r = 6 then 16/21 else
    let P := (Growth.pad (r-7)).x
    (11*P-4)/(15*P-6)

theorem sharp (E : Mask R) : Sharp E (target (effective E)) := by
  unfold target
  split
  · exact Coverage.small ‹_›
  split
  · exact three ‹_›
  split
  · apply four_five; omega
  split
  · exact six ‹_›
  exact seven_onward _ (by omega)

/-- The coverage theorem, over Borel probability measures on the joint
real coordinates, with a positive-length extremiser for every mask. -/
theorem main (E : Mask R) :
    (∀ B, PairwiseOK E B → possible E B (target (effective E))) ∧
    ∃ B, (∀ r i, B.l r i < B.u r i) ∧ PairwiseOK E B ∧
      ∀ q : ℝ, q ≤ 1 → possible E B q → q ≤ target (effective E) := by
  obtain ⟨h,B,hw,hp,hu⟩ := sharp E
  exact ⟨fun B hb => atomic.mpr (h B hb),B,hw,hp,fun q hq hf => hu q hq (atomic.mp hf)⟩

theorem pad_mono : Monotone (fun n => (Growth.pad n).x) :=
  monotone_nat_of_le_succ (fun n => (Growth.pad_ok n).1.2.1)

theorem below_three_quarters (r : ℕ) : target r < 3/4 ↔ 9 ≤ r := by
  by_cases h : 9 ≤ r
  · have hp : 3 ≤ (Growth.pad (r-7)).x := by
      have he : (Growth.pad 2).x = 3 := rfl
      rw [← he]
      exact pad_mono (show 2 ≤ r-7 by omega)
    rw [target,ite_eq_right (by omega : ¬ r < 3),ite_eq_right (by omega : ¬ r = 3),
        ite_eq_right (by omega : ¬r ≤ 5),ite_eq_right (by omega : ¬ r = 6)]
    dsimp only
    exact iff_of_true ((div_lt_iff₀ (by linarith : 0 < 15*(Growth.pad (r-7)).x-6)).mpr
      (by linarith)) h
  · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [target,Growth.pad]

theorem limit_gap (n : ℕ) :
    target (n+7) - 11/15 = 6 / (15*(15*(Growth.pad n).x-6)) := by
  have hp := (Growth.pad_ok n).2.2
  have hd : 0 < 15*(Growth.pad n).x-6 := by linarith
  have e : target (n+7) = (11*(Growth.pad n).x-4)/(15*(Growth.pad n).x-6) := by
    simp only [target,ite_eq_right (by omega : ¬n+7 < 3),ite_eq_right (by omega : ¬n+7 = 3),
      ite_eq_right (by omega : ¬n+7 ≤ 5),ite_eq_right (by omega : ¬n+7 = 6),Nat.add_sub_cancel]
  rw [e,eq_div_iff (by positivity),sub_mul]
  rw [mul_comm (15:ℝ) (15*(Growth.pad n).x-6),← mul_assoc,div_mul_cancel₀ _ hd.ne']
  ring

theorem strict_floor (r : ℕ) : 11/15 < target r := by
  by_cases h : 7 ≤ r
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm,← sub_pos,limit_gap]
    have hp := (Growth.pad_ok n).2.2
    exact div_pos (by norm_num) (by linarith)
  · have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [target]

open Filter
open scoped Topology

theorem limit : Tendsto target atTop (𝓝 (11/15)) := by
  have h (n : ℕ) : (n : ℝ) ≤ (Growth.pad (3*n)).x := by
    induction n with
    | zero => norm_num [Growth.pad]
    | succ n ih =>
      rw [Nat.mul_succ,Growth.recurrence,Nat.cast_succ]
      linarith [(Growth.pad_ok (3*n+1)).2.2]
  have ht : Tendsto (fun r : ℕ => 15*(15*(Growth.pad (r-7)).x-6)) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨n,hn⟩ := exists_nat_gt b
    filter_upwards [eventually_ge_atTop (3*n+7)] with r hr
    have he : (n : ℝ) ≤ (Growth.pad (r-7)).x := (h n).trans (pad_mono (by omega))
    linarith [(Growth.pad_ok (r-7)).2.2]
  have hd := tendsto_const_nhds.div_atTop (a:=(6:ℝ)) ht
  have hu : Tendsto (fun r : ℕ => 6 / (15*(15*(Growth.pad (r-7)).x-6)) + 11/15)
      atTop (𝓝 (11/15)) := by simpa using hd.add_const (11/15)
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 7] with r hr
  have hg := limit_gap (r-7)
  rw [Nat.sub_add_cancel hr] at hg
  linarith

end BlueSkies.Probability
