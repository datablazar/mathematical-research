import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The running maximum of a nonnegative process on a finite time interval.
The bound uses the squared increments of its square root and the absolute
conditional drifts of the original process. There is no jump bound and
no martingale assumption. Real division gives zero at a zero maximum. -/

open MeasureTheory Filter Finset
open scoped ProbabilityTheory

noncomputable section
namespace Running

/-- The one-step inequality with potential x²/M, including M=0. -/
theorem step {x y M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ M) :
    max M y + y^2 / max M y ≤
      M + x^2 / M + 2 * (x / M) * (y-x) + 4 * (√y-√x)^2 := by
  have hM : 0 ≤ M := hx.trans h
  rcases hM.eq_or_lt with hzero | hpos
  · have xzero := le_antisymm (h.trans hzero.ge) hx
    rw [← hzero, xzero, max_eq_right hy]
    rcases hy.eq_or_lt with hz | hp
    · simp [← hz]
    rw [show y^2 / y = y by field_simp]
    simp [Real.sq_sqrt hy]
    linarith
  -- Write x = a² and y = b². After multiplying through by M, the slack is
  -- (4M − (a+b)²)(b−a)² if the maximum stays put. At a new record it is
  -- (M+a²−2ab)² + 2(M−a²)(b−a)².
  have aux (a b : ℝ) (ha : a^2 ≤ M) :
      max M (b^2) + (b^2)^2 / max M (b^2) ≤
        M + (a^2)^2 / M + 2 * (a^2 / M) * (b^2-a^2) + 4 * (b-a)^2 := by
    rcases le_total (b^2) M with hb | hb
    · rw [max_eq_left hb]
      have ht : 0 ≤ 4*M - (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
      field_simp
      linarith only [mul_nonneg ht (sq_nonneg (b-a))]
    · rw [max_eq_right hb]
      have hp := hpos.trans_le hb
      rw [show (b^2)^2 / b^2 = b^2 by field_simp]
      field_simp
      linarith only [sq_nonneg (M + a^2 - 2*a*b),
        mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (b-a))]
  simpa only [Real.sq_sqrt hx, Real.sq_sqrt hy] using
    aux (√x) (√y) (by rwa [Real.sq_sqrt hx])

variable {Ω : Type*} {X : ℕ → Ω → ℝ} {n : ℕ}

/-- The maximum includes time zero and time n. -/
def maximum (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  (range (n+1)).sup' nonempty_range_add_one X

theorem maximum_le (ω : Ω) {c : ℝ} :
    maximum X n ω ≤ c ↔ ∀ j ≤ n, X j ω ≤ c := by
  rw [maximum, Finset.sup'_apply, Finset.sup'_le_iff]
  simp only [mem_range_succ_iff]

private lemma le_maximum (ω : Ω) : X n ω ≤ maximum X n ω :=
  (maximum_le ω).mp le_rfl n le_rfl

private lemma maximum_zero : maximum X 0 = X 0 := by
  simp [maximum]

private lemma maximum_succ : maximum X (n+1) = maximum X n ⊔ X (n+1) := by
  unfold maximum
  simp only [range_add_one (n := n+1)]
  rw [Finset.sup'_insert nonempty_range_add_one, sup_comm]

/-- The ratio Xᵢ/Mᵢ in the gain depends only on values through time i. -/
theorem pathwise (ω : Ω) (h0 : ∀ i ≤ n, 0 ≤ X i ω) :
    maximum X n ω + X n ω ^ 2 / maximum X n ω ≤
      2 * X 0 ω +
      ∑ i ∈ range n, (2 * ((X i ω / maximum X i ω) * (X (i+1) ω - X i ω)) +
        4 * (√(X (i+1) ω) - √(X i ω))^2) := by
  induction n with
  | zero =>
    rw [maximum_zero, sum_range_zero, add_zero, two_mul, pow_two, mul_div_assoc,
      mul_comm _ (X 0 ω / X 0 ω), div_self_mul_self]
  | succ i ih =>
    have h := ih (fun j hj => h0 j (hj.trans i.le_succ))
    have k := step (h0 i i.le_succ) (h0 _ le_rfl) (le_maximum (n := i) (X := X) ω)
    rw [maximum_succ, Pi.sup_apply, sum_range_succ]
    linarith only [h, k]

variable {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m₀}

private lemma adapted (ha : ∀ i ≤ n, StronglyMeasurable[ℱ i] (X i)) :
    StronglyMeasurable[ℱ n] (maximum X n) := by
  unfold maximum
  apply Measurable.stronglyMeasurable
  refine @Finset.measurable_sup' ℝ _ Ω (ℱ n) _ _ ℕ (range (n+1))
    nonempty_range_add_one X ?_
  intro i hi
  have hj := mem_range_succ_iff.mp hi
  exact ((ha i hj).mono (ℱ.mono hj)).measurable

theorem maximum_integrable (hi : ∀ i ≤ n, Integrable (X i) μ) :
    Integrable (maximum X n) μ := by
  induction n with
  | zero => rw [maximum_zero]; exact hi 0 le_rfl
  | succ i ih =>
    rw [maximum_succ]
    exact (ih (fun j hj => hi j (hj.trans i.le_succ))).sup (hi (i+1) le_rfl)

private lemma energy_integrable (ha : ∀ i ≤ n+1, StronglyMeasurable[ℱ i] (X i))
    (hi : ∀ i ≤ n+1, Integrable (X i) μ)
    (h0 : ∀ i ≤ n+1, ∀ᵐ ω ∂μ, 0 ≤ X i ω) :
    Integrable (fun ω => (√(X (n+1) ω) - √(X n ω))^2) μ := by
  have h (i : ℕ) (hj : i ≤ n+1) : Measurable (X i) :=
    ((ha i hj).mono (ℱ.le i)).measurable
  apply ((hi (n+1) le_rfl).add (hi n n.le_succ)).mono'
    (((h (n+1) le_rfl).sqrt.sub (h n n.le_succ).sqrt).pow_const 2).aestronglyMeasurable
  filter_upwards [h0 n n.le_succ, h0 _ le_rfl] with ω hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.sub_apply]
  nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
    mul_nonneg (Real.sqrt_nonneg (X (n+1) ω)) (Real.sqrt_nonneg (X n ω))]

private lemma ratio_bound (h0 : ∀ᵐ ω ∂μ, 0 ≤ X n ω) :
    ∀ᵐ ω ∂μ, ‖(X n / maximum X n) ω‖ ≤ 1 := by
  filter_upwards [h0] with ω hx
  have h := le_maximum (X := X) (n := n) ω
  rw [Pi.div_apply, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx (hx.trans h))]
  rcases (hx.trans h).eq_or_lt with hz | hp
  · simp [← hz]
  exact (div_le_one hp).mpr h

variable [SigmaFiniteFiltration μ ℱ]

-- Pull a bounded, present-measurable weight out of the conditional expectation.
private lemma test (i : ℕ) {q d : Ω → ℝ}
    (hq : StronglyMeasurable[ℱ i] q) (hb : ∀ᵐ ω ∂μ, ‖q ω‖ ≤ 1)
    (hd : Integrable d μ) :
    Integrable (q * d) μ ∧ (∫ ω, (q * d) ω ∂μ) ≤ ∫ ω, |μ[d | ℱ i] ω| ∂μ := by
  have hm := (hq.mono (ℱ.le i)).aestronglyMeasurable (μ := μ)
  have hqd : Integrable (q * d) μ := hd.bdd_mul hm hb
  have he := condExp_mul_of_stronglyMeasurable_left hq hqd hd
  refine ⟨hqd, ?_⟩
  rw [← integral_condExp (ℱ.le i) (f := q * d), integral_congr_ae he]
  have hc : Integrable (μ[d | ℱ i]) μ := integrable_condExp
  apply integral_mono_ae (integrable_condExp.congr he) hc.abs
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs] at h
  change q ω * μ[d | ℱ i] ω ≤ |μ[d | ℱ i] ω|
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

/-- A finite-horizon L¹ maximal estimate for a σ-finite filtration.
Only the values up to n are assumed adapted, integrable and nonnegative. -/
theorem integral_maximum (ha : ∀ i ≤ n, StronglyMeasurable[ℱ i] (X i))
    (hi : ∀ i ≤ n, Integrable (X i) μ)
    (h0 : ∀ i ≤ n, ∀ᵐ ω ∂μ, 0 ≤ X i ω) :
    (∫ ω, maximum X n ω ∂μ) ≤
      2 * (∫ ω, X 0 ω ∂μ) +
      2 * (∑ i ∈ range n, ∫ ω, |μ[X (i+1) - X i | ℱ i] ω| ∂μ) +
      4 * (∑ i ∈ range n, ∫ ω, (√(X (i+1) ω) - √(X i ω))^2 ∂μ) := by
  let J (i : ℕ) := (X i / maximum X i) * (X (i+1) - X i)
  let E (i : ℕ) (ω : Ω) := (√(X (i+1) ω) - √(X i ω))^2
  have hj (i : ℕ) (h : i ∈ range n) :
      Integrable (J i) μ ∧
      (∫ ω, J i ω ∂μ) ≤ ∫ ω, |μ[X (i+1) - X i | ℱ i] ω| ∂μ := by
    have hle := mem_range.mp h
    exact test (ℱ := ℱ) i
      ((ha i hle.le).div (adapted fun j hj => ha j (hj.trans hle.le)))
      (ratio_bound (h0 i hle.le)) ((hi (i+1) hle).sub (hi i hle.le))
  have he (i : ℕ) (h : i ∈ range n) : Integrable (E i) μ := by
    have hle := mem_range.mp h
    exact energy_integrable (n := i) (ℱ := ℱ) (fun j hj => ha j (hj.trans hle))
      (fun j hj => hi j (hj.trans hle)) (fun j hj => h0 j (hj.trans hle))
  have hterm (i : ℕ) (h : i ∈ range n) :
      Integrable (fun ω => 2 * J i ω + 4 * E i ω) μ :=
    ((hj i h).1.const_mul 2).add ((he i h).const_mul 4)
  have hstart := (hi 0 (Nat.zero_le n)).const_mul 2
  have hpos : ∀ᵐ ω ∂μ, ∀ i ≤ n, 0 ≤ X i ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun h => h0 i h
  calc
    _ ≤ ∫ ω, 2 * X 0 ω + ∑ i ∈ range n, (2 * J i ω + 4 * E i ω) ∂μ := by
      apply integral_mono_ae (maximum_integrable hi)
        (hstart.add (integrable_finsetSum _ hterm))
      filter_upwards [hpos] with ω h
      have m := (h n le_rfl).trans (le_maximum (X := X) ω)
      exact (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) m)).trans (pathwise ω h)
    _ = 2 * (∫ ω, X 0 ω ∂μ) +
        ∑ i ∈ range n, (2 * (∫ ω, J i ω ∂μ) + 4 * (∫ ω, E i ω ∂μ)) := by
      rw [integral_add hstart (integrable_finsetSum _ hterm), integral_const_mul,
        integral_finsetSum _ hterm]
      congr 1
      apply Finset.sum_congr rfl
      intro i h
      rw [integral_add ((hj i h).1.const_mul 2) ((he i h).const_mul 4),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      rw [add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro i h
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hj i h).2 (by norm_num)) _


/-- A tangent below the squared distance, continued linearly at small
    inputs. The argument x is the square root of the score. -/
def guardValue (a x : ℝ) : ℝ :=
  if 2*x ≤ a then a^2/2 - x^2 else (x-a)^2

def guardSlope (a x : ℝ) : ℝ :=
  if 2*x ≤ a then -1 else 1-a/x

theorem guard_lower {a x : ℝ} (hx : 0 ≤ x) :
    (x-a)^2 ≤ 2 * guardValue a x := by
  unfold guardValue
  split
  · rename_i h
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr h), sq_nonneg x]
  · nlinarith only [sq_nonneg (x-a)]

theorem guard_bounded {a x : ℝ} (ha : 0 ≤ a) :
    |guardSlope a x| ≤ 1 := by
  unfold guardSlope
  split
  · norm_num
  · rename_i h
    have hx : 0 < x := by linarith
    rw [abs_le]
    have hle := (div_le_iff₀ hx).mpr (le_of_not_ge h)
    constructor <;> linarith [div_nonneg ha hx.le]

theorem guard_step {a x y : ℝ} (ha : 0 ≤ a) :
    guardValue a y ≤ guardValue a x + guardSlope a x * (y^2-x^2) +
       2 * (y-x)^2 := by
  unfold guardSlope guardValue
  by_cases h : 2*x ≤ a
  · rw [ite_eq_left h, ite_eq_left h]
    split
    · linarith only [sq_nonneg (y-x)]
    · rename_i k
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (le_of_not_ge k)),
        sq_nonneg (a-2*x)]
  · have hx : 0 < x := by linarith
    have aux : (y-a)^2 ≤ (x-a)^2 + (1-a/x)*(y^2-x^2) + 2*(y-x)^2 := by
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sq_nonneg (y-x))]
    rw [ite_eq_right h, ite_eq_right h]
    apply le_trans _ aux
    split
    · nlinarith only [sq_nonneg (a-2*y)]
    · exact le_rfl

private lemma guard_initial {a : ℝ} (ha : 0 ≤ a) : guardValue a a = 0 := by
  unfold guardValue
  split
  · rename_i h
    have he : a ≤ 0 := by linarith
    rw [he.antisymm ha]
    norm_num
  · ring


theorem bridge_pathwise (ω : Ω) (h0 : ∀ i ≤ n, 0 ≤ X i ω) :
    (√(X n ω) - √(X 0 ω))^2 ≤
      ∑ i ∈ range n,
        (2 * (guardSlope (√(X 0 ω)) (√(X i ω)) * (X (i+1) ω - X i ω)) +
          4 * (√(X (i+1) ω) - √(X i ω))^2) := by
  let V (i : ℕ) := 2 * guardValue (√(X 0 ω)) (√(X i ω))
  have v0 : V 0 = 0 := by simp only [V, guard_initial (Real.sqrt_nonneg _), mul_zero]
  refine le_trans (guard_lower (a := √(X 0 ω)) (Real.sqrt_nonneg (X n ω))) ?_
  change V n ≤ _
  calc
    V n = ∑ i ∈ range n, (V (i+1) - V i) := by
      rw [sum_range_sub, v0, sub_zero]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      have hs := guard_step (x := √(X i ω)) (y := √(X (i+1) ω)) (Real.sqrt_nonneg (X 0 ω))
      rw [Real.sq_sqrt (h0 (i+1) h), Real.sq_sqrt (h0 i h.le)] at hs
      dsimp only [V]
      linarith only [hs]

/-- Bridge from arbitrary short steps to the expected squared difference
of the square roots at the two endpoints. -/
theorem integral_bridge (ha : ∀ i ≤ n, StronglyMeasurable[ℱ i] (X i))
    (hi : ∀ i ≤ n, Integrable (X i) μ)
    (h0 : ∀ i ≤ n, ∀ᵐ ω ∂μ, 0 ≤ X i ω) :
    (∫ ω, (√(X n ω) - √(X 0 ω))^2 ∂μ) ≤
      2 * (∑ i ∈ range n, ∫ ω, |μ[X (i+1) - X i | ℱ i] ω| ∂μ) +
      4 * (∑ i ∈ range n, ∫ ω, (√(X (i+1) ω) - √(X i ω))^2 ∂μ) := by
  let q (i : ℕ) (ω : Ω) := guardSlope (√(X 0 ω)) (√(X i ω))
  let J (i : ℕ) := q i * (X (i+1) - X i)
  let E (i : ℕ) (ω : Ω) := (√(X (i+1) ω) - √(X i ω))^2
  have hj (i : ℕ) (h : i ∈ range n) :
      Integrable (J i) μ ∧
      (∫ ω, J i ω ∂μ) ≤ ∫ ω, |μ[X (i+1) - X i | ℱ i] ω| ∂μ := by
    have hle := mem_range.mp h
    have sa : StronglyMeasurable[ℱ i] (q i) := by
      let _ : MeasurableSpace Ω := ℱ i
      have hu : Measurable (fun ω => √(X 0 ω)) :=
        ((ha 0 (Nat.zero_le n)).mono (ℱ.mono (Nat.zero_le i))).measurable.sqrt
      have hv : Measurable (fun ω => √(X i ω)) := (ha i hle.le).measurable.sqrt
      exact (Measurable.ite (measurableSet_le (measurable_const.mul hv) hu)
        measurable_const (measurable_const.sub (hu.div hv))).stronglyMeasurable
    have sb : ∀ᵐ ω ∂μ, ‖q i ω‖ ≤ 1 := by
      apply Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs]
      exact guard_bounded (Real.sqrt_nonneg _)
    exact test (ℱ := ℱ) i sa sb ((hi (i+1) hle).sub (hi i hle.le))
  have he (i : ℕ) (h : i ∈ range n) : Integrable (E i) μ := by
    have hle := mem_range.mp h
    exact energy_integrable (n := i) (ℱ := ℱ) (fun j hj => ha j (hj.trans hle))
      (fun j hj => hi j (hj.trans hle)) (fun j hj => h0 j (hj.trans hle))
  have hterm (i : ℕ) (h : i ∈ range n) :
      Integrable (fun ω => 2 * J i ω + 4 * E i ω) μ :=
    ((hj i h).1.const_mul 2).add ((he i h).const_mul 4)
  have hpos : ∀ᵐ ω ∂μ, ∀ i ≤ n, 0 ≤ X i ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun h => h0 i h
  have hmeas (i : ℕ) (h : i ≤ n) : Measurable (X i) :=
    ((ha i h).mono (ℱ.le i)).measurable
  have hiend : Integrable (fun ω => (√(X n ω) - √(X 0 ω))^2) μ := by
    apply ((hi n le_rfl).add (hi 0 (Nat.zero_le n))).mono'
      (((hmeas n le_rfl).sqrt.sub (hmeas 0 (Nat.zero_le n)).sqrt).pow_const 2).aestronglyMeasurable
    filter_upwards [h0 0 (Nat.zero_le n), h0 n le_rfl] with ω hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.sub_apply]
    nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy,
      mul_nonneg (Real.sqrt_nonneg (X n ω)) (Real.sqrt_nonneg (X 0 ω))]
  calc
    _ ≤ ∫ ω, ∑ i ∈ range n, (2 * J i ω + 4 * E i ω) ∂μ := by
      apply integral_mono_ae hiend (integrable_finsetSum _ hterm)
      filter_upwards [hpos] with ω h
      exact bridge_pathwise ω h
    _ = ∑ i ∈ range n, (2 * (∫ ω, J i ω ∂μ) + 4 * (∫ ω, E i ω ∂μ)) := by
      rw [integral_finsetSum _ hterm]
      apply Finset.sum_congr rfl
      intro i h
      rw [integral_add ((hj i h).1.const_mul 2) ((he i h).const_mul 4),
        integral_const_mul, integral_const_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i h
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hj i h).2 (by norm_num)) _


end Running

#print axioms Running.step
#print axioms Running.maximum_le
#print axioms Running.pathwise
#print axioms Running.maximum_integrable
#print axioms Running.integral_maximum

#print axioms Running.integral_bridge
