import Scales
import LocalMass
import Resample
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-! A direct product-law proof of the lower estimate on a frequency
line. The displacements are independent, with the same probability law
μ in each coordinate. All scales and both signs of the components of
the integer frequency are allowed. -/

open MeasureTheory Finset Filter
open scoped ENNReal
noncomputable section
namespace Concentration

variable {ι : Type*} [Fintype ι] {μ : Measure ℝ}
  {M : ℕ} {k : ι → ℤ} {w : ι → ℕ} {j : ℤ} {c t : ℝ}

def multiplier (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) (i : ι) : ℝ :=
  (k i : ℝ) * ((2:ℝ)^(w i))^j

def average (M : ℕ) (μ : Measure ℝ) (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) (t : ℝ) : ℝ :=
  ∫ x, fejer M (t - ∑ i, multiplier k w j i * x i) ∂iid ι μ

/-- A supremum over all dyadic scales, including scales below one. -/
def maximal (M : ℕ) (μ : Measure ℝ) (k : ι → ℤ) (w : ι → ℕ) (t : ℝ) : ℝ :=
  ⨆ j : ℤ, average M μ k w j t

variable [IsProbabilityMeasure μ]

private theorem int_kernel (a : ι → ℝ) (M : ℕ) (t : ℝ) :
    Integrable (fun x => fejer M (t - ∑ i, a i * x i)) (iid ι μ) := by
  exact fejer_integrable M (Measurable.aemeasurable (by fun_prop))

theorem average_bounds (M : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) (t : ℝ) :
    0 ≤ average M μ k w j t ∧ average M μ k w j t ≤ M := by
  constructor
  · exact integral_nonneg (fun _ => positive _ _)
  apply le_trans (integral_mono (int_kernel (μ := μ) (multiplier k w j) M t)
    (integrable_const (M:ℝ)) (fun x => (le_abs_self _).trans (fejer_bound M _)))
  simp

theorem average_measurable (M : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) : Measurable (average M μ k w j) := by
  have cont : Continuous (fun z : ℝ × (ι → ℝ) =>
      fejer M (z.1 - ∑ i, multiplier k w j i * z.2 i)) :=
    (Concentration.continuous M).comp (by fun_prop)
  exact (cont.stronglyMeasurable.integral_prod_right' (ν := iid ι μ)).measurable

theorem average_le_maximal (j : ℤ) :
    average M μ k w j t ≤ maximal M μ k w t := by
  exact le_ciSup ⟨(M:ℝ),by rintro y ⟨l,rfl⟩; exact (average_bounds M μ k w l t).2⟩ j

theorem maximal_bounds (M : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ι → ℤ) (w : ι → ℕ) (t : ℝ) :
    0 ≤ maximal M μ k w t ∧ maximal M μ k w t ≤ M := by
  exact ⟨(average_bounds M μ k w 0 t).1.trans (average_le_maximal _),
    ciSup_le (fun j => (average_bounds M μ k w j t).2)⟩

theorem maximal_measurable (M : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k : ι → ℤ) (w : ι → ℕ) : Measurable (maximal M μ k w) :=
  Measurable.iSup (average_measurable M μ k w)

omit [IsProbabilityMeasure μ] in
theorem maximal_periodic (M : ℕ) (μ : Measure ℝ)
    (k : ι → ℤ) (w : ι → ℕ) : Function.Periodic (maximal M μ k w) (2*Real.pi) := by
  intro t
  unfold maximal
  apply iSup_congr
  intro j
  unfold average
  apply integral_congr_ae
  filter_upwards with x
  rw [add_sub_right_comm,fejer_periodic]

theorem maximal_integrable (a b : ℝ) :
    IntervalIntegrable (maximal M μ k w) volume a b := by
  rw [intervalIntegrable_iff]
  apply (integrableOn_const (C := (M:ℝ)) measure_uIoc_lt_top.ne).mono'
    (maximal_measurable M μ k w).aestronglyMeasurable
  filter_upwards with x
  have h := maximal_bounds M μ k w x
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

variable [Nonempty ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem selected (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) :
    ∃ i, |multiplier k w j i| = radius k w j ∧
      ∀ l, |multiplier k w j l| ≤ |multiplier k w j i| := by
  have eq : radius k w j = univ.sup' univ_nonempty (fun i => |multiplier k w j i|) := by
    simp [radius,multiplier,abs_mul]
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι))
    (fun i => |multiplier k w j i|)
  exact ⟨i,(eq.trans hi).symm,fun l => hi ▸ le_sup' (fun m => |multiplier k w j m|) (mem_univ l)⟩

private theorem other_small {a x : ι → ℝ} {i : ι}
    (h : ∀ l, |a l| ≤ |a i|) (hx : ∀ l, l ≠ i → |x l| ≤ 1/(Fintype.card ι : ℝ)) :
    |∑ l ∈ univ.erase i, a l*x l| ≤ |a i| := by
  have d : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  calc
    _ ≤ ∑ l ∈ univ.erase i, |a l*x l| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ univ.erase i, |a i| * (1/(Fintype.card ι : ℝ)) := by
      refine sum_le_sum ?_
      intro l hl
      rw [abs_mul]
      exact mul_le_mul (h l) (hx l (mem_erase.mp hl).1) (abs_nonneg _) (abs_nonneg _)
    _ ≤ ∑ _l : ι, |a i| * (1/(Fintype.card ι : ℝ)) :=
      sum_le_univ_sum_of_nonneg (fun _ => by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; field_simp

def boxProbability (μ : Measure ℝ) (d : ℕ) : ℝ :=
  μ.real (Set.Icc (-(1/(d:ℝ))) (1/d)) ^ (d-1)

omit [IsProbabilityMeasure μ] in
theorem box_pos {d : ℕ} (hd : 0 < d) (hc : 0 < c) (law : LocalMass μ c) :
    0 < boxProbability μ d := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h : 1/(d:ℝ) ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hd' |>.trans (by norm_num)
  have h0 : 0 < 1/(d:ℝ) := by positivity
  unfold boxProbability
  apply pow_pos
  exact lt_of_lt_of_le (mul_pos hc (show 0 < 1/(d:ℝ) - -(1/d) by linarith))
    (law _ _ (by linarith) (by linarith) (by linarith))

/-- Condition on all the displacements except one realising the
maximum scale. Their joint small-box event has mass exactly α. -/
theorem average_lower (hm : 0 < M) (hc : 0 < c) (law : LocalMass μ c)
    (ht : 1/(M:ℝ) ≤ t) (hr : t ≤ radius k w j) :
    boxProbability μ (Fintype.card ι) * c / radius k w j ≤ average M μ k w j t := by
  obtain ⟨i,hri,hi⟩ := selected k w j
  let a := multiplier k w j
  let E := {x : ι → ℝ | ∀ l, l ≠ i → |x l| ≤ 1/(Fintype.card ι : ℝ)}
  let R (x : ι → ℝ) := ∑ l ∈ univ.erase i, a l*x l
  let f (x : ι → ℝ) := fejer M (t - ∑ l, a l*x l)
  have fi : Integrable f (iid ι μ) := int_kernel a M t
  have mE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => measurableSet_le (show Measurable (fun x : ι → ℝ => |x l|) from (continuous_apply l).abs.measurable) measurable_const
  have eq (x : ι → ℝ) (v : ℝ) :
      f (Function.update x i v) = fejer M (t-R x - a i*v) := by
    unfold f R
    rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
    have h : (∑ l ∈ univ.erase i, a l * Function.update x i v l) =
        ∑ l ∈ univ.erase i, a l*x l := by
      exact sum_congr rfl (fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1])
    rw [h,sub_add_eq_sub_sub]
  have ht0 : 0 < t := (show 0 < 1/(M:ℝ) by positivity).trans_le ht
  have mass : (iid ι μ).real E = boxProbability μ (Fintype.card ι) := box_mass μ i _
  calc
    _ = (iid ι μ).real E * (c / radius k w j) := by rw [mass, mul_div_assoc]
    _ = ∫ _x in E, c / radius k w j ∂iid ι μ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ x in E, ∫ z, f (Function.update x i z) ∂μ ∂iid ι μ := by
      apply setIntegral_mono_on (integrable_const _).integrableOn
        (resample_integrable μ i fi).integrableOn mE
      intro x hx
      simp_rw [eq]
      rw [← hri]
      apply single_average hm hc law ((ht.trans hr).trans_eq hri.symm)
      have r : |R x| ≤ |a i| := other_small hi hx
      apply (abs_sub _ _).trans
      rw [abs_of_pos ht0]
      exact (add_le_add (hr.trans_eq hri.symm) r).trans_eq (two_mul _).symm
    _ ≤ ∫ x, ∫ z, f (Function.update x i z) ∂μ ∂iid ι μ :=
      setIntegral_le_integral (resample_integrable μ i fi)
        (Eventually.of_forall (fun _ => integral_nonneg (fun _ => positive _ _)))
    _ = average M μ k w j t := (resample μ i fi).symm

theorem maximal_profile {Λ : ℕ} (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ Λ)
    (hm : 0 < M) (hc : 0 < c) (law : LocalMass μ c) (ht : 1/(M:ℝ) ≤ t) :
    (boxProbability μ (Fintype.card ι) * c / (2:ℝ)^Λ) / t ≤ maximal M μ k w t := by
  have tp : 0 < t := (show 0 < 1/(M:ℝ) by positivity).trans_le ht
  obtain ⟨j,_,lo,hi⟩ := choose_scale hk hw hl tp
  have ap := box_pos (d := Fintype.card ι) Fintype.card_pos hc law
  rw [div_div]
  exact (div_le_div_of_nonneg_left (mul_pos ap hc).le (tp.trans_le lo) hi).trans
    ((average_lower hm hc law ht lo).trans (average_le_maximal j))

end Concentration
#print axioms Concentration.average_lower
#print axioms Concentration.maximal_profile
