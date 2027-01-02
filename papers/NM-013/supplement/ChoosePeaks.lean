import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Selecting disjoint peaks in the planar lower construction.
The finite index set need not be an interval. The estimates require
neither independence nor separation of the underlying random variables.
The Fourier bounds for the two overlap sums are separate arguments. -/

open Finset MeasureTheory Real
noncomputable section
namespace ChoosePeaks

variable {Ω : Type*} {s : Finset ℕ} {H G : ℕ → Ω → ℝ} {c : ℝ}

/-- Ties are discarded. Earlier errors have total budget c times the peak. -/
def keep (s : Finset ℕ) (H G : ℕ → Ω → ℝ) (c : ℝ) (j : ℕ) : Set Ω :=
  {x | (∀ i ∈ s.erase j, H i x < H j x) ∧
    (∑ i ∈ s with i < j, G i x) ≤ c * H j x}

theorem disjoint (s : Finset ℕ) (H G : ℕ → Ω → ℝ) (c : ℝ) :
    (s : Set ℕ).PairwiseDisjoint (keep s H G c) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro x xi xj
  exact (xi.1 j (mem_erase.mpr ⟨hij.symm, hj⟩)).not_ge
    (xj.1 i (mem_erase.mpr ⟨hij, hi⟩)).le

/-- Arbitrary signs and vector errors are allowed. -/
theorem previous_error {E : Type*} [NormedAddCommGroup E] (e : ℕ → Ω → E)
    {j : ℕ} {x : Ω} (hx : x ∈ keep s H G c j)
    (he : ∀ i ∈ s, i < j → ‖e i x‖ ≤ G i x) :
    ‖∑ i ∈ s with i < j, e i x‖ ≤ c * H j x := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum fun i hi =>
    he i (mem_filter.mp hi).1 (mem_filter.mp hi).2).trans hx.2

private lemma past_charge {t : Finset ℕ} {g : ℕ → ℝ} {h : ℝ} (hc : 0 < c)
    (hg : ∀ i ∈ t, 0 ≤ g i) (hh : 0 ≤ h) (loss : c * h ≤ ∑ i ∈ t, g i) :
    h ≤ (√c)⁻¹ * ∑ i ∈ t, √(g i * h) := by
  rw [le_inv_mul_iff₀ (sqrt_pos.mpr hc)]
  have hsum := sum_sq_le_sq_sum_of_nonneg (s := t)
    (f := fun i => √(g i * h)) (fun i _ => sqrt_nonneg _)
  have bound : (√c * h)^2 ≤ (∑ i ∈ t, √(g i * h))^2 := by
    rw [mul_pow, sq_sqrt hc.le, sq h, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right loss hh).trans ?_
    rw [sum_mul]
    exact le_trans (sum_le_sum fun i hi =>
      (sq_sqrt (mul_nonneg (hg i hi) hh)).ge) hsum
  exact le_of_sq_le_sq bound (sum_nonneg fun _ _ => sqrt_nonneg _)

/-- Pointwise estimate for each candidate. The first sum charges competing
peaks, the second charges only the errors preceding this candidate. -/
theorem pointwise (hc : 0 < c) (x : Ω) (hH : ∀ i ∈ s, 0 ≤ H i x)
    (hG : ∀ i ∈ s, 0 ≤ G i x) {j : ℕ} (hj : j ∈ s) :
    H j x ≤ (keep s H G c j).indicator (H j) x +
      (∑ i ∈ s.erase j, √(H i x * H j x)) +
      (√c)⁻¹ * ∑ i ∈ s with i < j, √(G i x * H j x) := by
  have nn := hH j hj
  have a : 0 ≤ (keep s H G c j).indicator (H j) x := by
    by_cases h : x ∈ keep s H G c j
    · simpa only [Set.indicator_of_mem h] using nn
    rw [Set.indicator_of_notMem h]
  have b : 0 ≤ ∑ i ∈ s.erase j, √(H i x * H j x) :=
    sum_nonneg fun _ _ => sqrt_nonneg _
  have d : 0 ≤ (√c)⁻¹ * ∑ i ∈ s with i < j, √(G i x * H j x) :=
    mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (sum_nonneg fun _ _ => sqrt_nonneg _)
  by_cases win : ∀ i ∈ s.erase j, H i x < H j x
  · by_cases small : (∑ i ∈ s with i < j, G i x) ≤ c * H j x
    · have h : x ∈ keep s H G c j := ⟨win, small⟩
      rw [Set.indicator_of_mem h]
      exact (le_add_of_nonneg_right b).trans (le_add_of_nonneg_right d)
    exact (past_charge (g := fun i => G i x) hc
      (fun i hi => hG i (mem_filter.mp hi).1) nn (le_of_not_ge small)).trans
      (le_add_of_nonneg_left (add_nonneg a b))
  push Not at win
  obtain ⟨i, hi, big⟩ := win
  have hpair : H j x ≤ √(H i x * H j x) := by
    apply (le_sqrt nn (mul_nonneg (hH i (mem_of_mem_erase hi)) nn)).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_right big nn
  have pay := single_le_sum (f := fun i => √(H i x * H j x)) (fun _ _ => sqrt_nonneg _) hi
  exact (hpair.trans pay).trans
    ((le_add_of_nonneg_left a).trans (le_add_of_nonneg_right d))

variable [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable (mH : ∀ i ∈ s, Measurable (H i))
    (mG : ∀ i ∈ s, Measurable (G i)) (c : ℝ) {j : ℕ} (hj : j ∈ s) :
    MeasurableSet (keep s H G c j) := by
  unfold keep
  rw [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact (s.erase j).measurableSet_biInter fun i hi =>
      measurableSet_lt (mH i (mem_of_mem_erase hi)) (mH j hj)
  exact measurableSet_le ((s.filter (· < j)).measurable_fun_sum
    fun i hi => mG i (mem_filter.mp hi).1) (measurable_const.mul (mH j hj))

private lemma pair_integrable {f g : Ω → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (mf : Measurable f) (mg : Measurable g)
    (if' : Integrable f μ) (ig : Integrable g μ) :
    Integrable (fun x => √(f x * g x)) μ := by
  refine (if'.add ig).mono' (mf.mul mg).sqrt.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), Pi.add_apply, sqrt_le_iff]
  exact ⟨add_nonneg (hf x) (hg x), by
    nlinarith only [sq_nonneg (f x), sq_nonneg (g x), mul_nonneg (hf x) (hg x)]⟩

/-- Integrated selection bound for any measure. The first loss counts
ordered pairs of distinct indices. The second counts only i < j. -/
theorem retained (hc : 0 < c) (hH : ∀ i ∈ s, ∀ x, 0 ≤ H i x)
    (hG : ∀ i ∈ s, ∀ x, 0 ≤ G i x)
    (mH : ∀ i ∈ s, Measurable (H i)) (mG : ∀ i ∈ s, Measurable (G i))
    (iH : ∀ i ∈ s, Integrable (H i) μ) (iG : ∀ i ∈ s, Integrable (G i) μ) :
    (∑ j ∈ s, ∫ x, H j x ∂μ) -
      (∑ j ∈ s, ∑ i ∈ s.erase j, ∫ x, √(H i x * H j x) ∂μ) -
      (√c)⁻¹ * (∑ j ∈ s, ∑ i ∈ s with i < j, ∫ x, √(G i x * H j x) ∂μ) ≤
        ∑ j ∈ s, ∫ x in keep s H G c j, H j x ∂μ := by
  rw [sub_le_iff_le_add, sub_le_iff_le_add, add_right_comm, mul_sum,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hm := measurable mH mG c hj
  have e := (iH j hj).indicator hm
  have b (i : ℕ) (hi : i ∈ s.erase j) :
      Integrable (fun x => √(H i x * H j x)) μ := by
    have hi' := mem_of_mem_erase hi
    exact pair_integrable (hH i hi') (hH j hj) (mH i hi') (mH j hj) (iH i hi') (iH j hj)
  have d (i : ℕ) (hi : i ∈ s.filter (· < j)) :
      Integrable (fun x => √(G i x * H j x)) μ := by
    have hi' := (mem_filter.mp hi).1
    exact pair_integrable (hG i hi') (hH j hj) (mG i hi') (mH j hj) (iG i hi') (iH j hj)
  have ib := integrable_finsetSum _ b
  have id' := (integrable_finsetSum _ d).const_mul (√c)⁻¹
  rw [← integral_indicator hm, ← integral_finsetSum _ b, ← integral_finsetSum _ d,
    ← integral_const_mul, ← integral_add' e ib, ← integral_add' (e.add ib) id']
  exact integral_mono (iH j hj) ((e.add ib).add id') fun x =>
    pointwise hc x (fun i hi => hH i hi x) (fun i hi => hG i hi x) hj

end ChoosePeaks

#print axioms ChoosePeaks.disjoint
#print axioms ChoosePeaks.previous_error
#print axioms ChoosePeaks.pointwise
#print axioms ChoosePeaks.measurable
#print axioms ChoosePeaks.retained
