import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith

/-! Positive tests on a filtered measure space. For the bounded-displacement
path, w i is the infimum of the test ratio on the box at level i, W is
the terminal ratio and F is the terminal vector. The path construction,
measurability of these infima and identification of the conditional means
with spatial averages are external to this file. -/

open MeasureTheory Filter Finset
open scoped ProbabilityTheory Topology InnerProductSpace

noncomputable section
namespace PositiveTests

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m₀} {w : ℕ → Ω → ℝ} {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Ω → E}

/-- Increases of the running lower bounds, with previous value zero at time zero. -/
def increment (w : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => w 0
  | i+1 => w (i+1) - w i

private lemma sum_increment (w : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ range (n+1), increment w i ω = w n ω := by
  induction n with
  | zero => simp [increment]
  | succ n ih => rw [sum_range_succ, ih, increment, Pi.sub_apply, add_sub_cancel]

private lemma adapted_increment (ha : ∀ i ≤ n, StronglyMeasurable[ℱ i] (w i)) :
    StronglyMeasurable[ℱ n] (increment w n) := by
  cases n with
  | zero => exact ha 0 le_rfl
  | succ i =>
    exact (ha (i+1) le_rfl).sub ((ha i i.le_succ).mono (ℱ.mono i.le_succ))

variable [SigmaFiniteFiltration μ ℱ]

private lemma pull_out (i : ℕ) {c : Ω → ℝ}
    (hc : StronglyMeasurable[ℱ i] c) (hf : Integrable F μ)
    (hi : Integrable (c • F) μ) :
    (∫ ω, c ω • F ω ∂μ) = ∫ ω, c ω • μ[F | ℱ i] ω ∂μ := by
  have hp := condExp_smul_of_aestronglyMeasurable_left hc.aestronglyMeasurable hi hf
  exact (integral_condExp (ℱ.le i) (f := c • F) (μ := μ)).symm.trans (integral_congr_ae hp)

/-- Finite-horizon conditioning and telescoping. Even signed increments work
provided their products with the terminal vector are integrable. -/
theorem test_decomposition_fin (hf : Integrable F μ)
    (ha : ∀ i ≤ n, StronglyMeasurable[ℱ i] (w i))
    (hi : ∀ i ≤ n, Integrable (increment w i • F) μ) :
    (∫ ω, w n ω • F ω ∂μ) =
      ∑ i ∈ range (n+1), ∫ ω, increment w i ω • μ[F | ℱ i] ω ∂μ := by
  calc
    _ = ∫ ω, ∑ i ∈ range (n+1), increment w i ω • F ω ∂μ := by
      simp_rw [← sum_smul, sum_increment]
    _ = ∑ i ∈ range (n+1), ∫ ω, increment w i ω • F ω ∂μ :=
      integral_finsetSum _ fun i h => hi i (mem_range_succ_iff.mp h)
    _ = _ := by
      refine sum_congr rfl fun i h => ?_
      have hi' := mem_range_succ_iff.mp h
      exact pull_out (ℱ := ℱ) i (adapted_increment fun j hj => ha j (hj.trans hi')) hf (hi i hi')

/-- Directional gap for a vector e in the closed unit ball. -/
def gap (e x : E) : ℝ := ‖x‖ - ⟪e, x⟫_ℝ

omit [CompleteSpace E] in
private lemma gap_nonneg {e : E} (he : ‖e‖ ≤ 1) (x : E) : 0 ≤ gap e x :=
  sub_nonneg.mpr ((real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) he))

omit [CompleteSpace E] in
private lemma gap_sum_le {e : E} (s : Finset ℕ) (v : ℕ → E) :
    gap e (∑ i ∈ s, v i) ≤ ∑ i ∈ s, gap e (v i) := by
  unfold gap
  rw [inner_sum, sum_sub_distrib]
  exact sub_le_sub (norm_sum_le _ _) le_rfl

private lemma weighted_gap {e : E} (he : ‖e‖ ≤ 1) {Z : Ω → E} (hz : Integrable Z μ)
    {c : Ω → ℝ} (hc : AEStronglyMeasurable c μ) {B : ℝ}
    (hb : ∀ᵐ ω ∂μ, 0 ≤ c ω ∧ c ω ≤ B) :
    gap e (∫ ω, c ω • Z ω ∂μ) ≤ B * ((∫ ω, ‖Z ω‖ ∂μ) - ⟪e, ∫ ω, Z ω ∂μ⟫_ℝ) := by
  have hi : Integrable (fun ω => c ω • Z ω) μ := by
    apply hz.bdd_smul B hc
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  unfold gap
  rw [← integral_inner hi, ← integral_inner hz, ← integral_sub hz.norm (hz.const_inner e),
      ← integral_const_mul]
  refine (sub_le_sub (norm_integral_le_integral_norm _) le_rfl).trans ?_
  rw [← integral_sub hi.norm (hi.const_inner e)]
  apply integral_mono_ae (hi.norm.sub (hi.const_inner e))
    ((hz.norm.sub (hz.const_inner e)).const_mul B)
  filter_upwards [hb] with ω h
  simp only [Pi.sub_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h.1, real_inner_smul_right, ← mul_sub]
  exact mul_le_mul_of_nonneg_right h.2 (gap_nonneg he _)

/-- Each level contributes at most its deterministic weight cap times
the mean increase of length, in a supporting direction at the initial mean. -/
theorem positive_test_fin (hf : Integrable F μ)
    (ha : ∀ i ≤ n, StronglyMeasurable[ℱ i] (w i))
    {B : ℕ → ℝ} (hb : ∀ i ≤ n, ∀ᵐ ω ∂μ, 0 ≤ increment w i ω ∧ increment w i ω ≤ B i)
    {e : E} (he : ‖e‖ ≤ 1) (heF : ⟪e, ∫ ω, F ω ∂μ⟫_ℝ = ‖∫ ω, F ω ∂μ‖) :
    0 ≤ gap e (∫ ω, w n ω • F ω ∂μ) ∧
    gap e (∫ ω, w n ω • F ω ∂μ) ≤
      ∑ i ∈ range (n+1), B i * ((∫ ω, ‖μ[F | ℱ i] ω‖ ∂μ) - ‖∫ ω, F ω ∂μ‖) := by
  have hm (i) (h : i ≤ n) : AEStronglyMeasurable (increment w i) μ :=
    ((adapted_increment (ℱ := ℱ) fun j hj => ha j (hj.trans h)).mono (ℱ.le i)).aestronglyMeasurable
  have hi (i) (h : i ≤ n) : Integrable (increment w i • F) μ := by
    apply hf.bdd_smul (B i) (hm i h)
    filter_upwards [hb i h] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2
  refine ⟨gap_nonneg he _, ?_⟩
  rw [test_decomposition_fin hf ha hi]
  refine (gap_sum_le _ _).trans (sum_le_sum fun i h => ?_)
  have hle := mem_range_succ_iff.mp h
  have hz : Integrable μ[F | ℱ i] μ := integrable_condExp
  have hl := weighted_gap he hz (hm i hle) (hb i hle)
  rwa [integral_condExp (ℱ.le i), heF] at hl

variable {W : Ω → ℝ}

private lemma hasSum_increment (h0 : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ increment w i ω)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (W ω))) :
    ∀ᵐ ω ∂μ, HasSum (fun i => increment w i ω) (W ω) := by
  filter_upwards [ae_all_iff.mpr h0, hl] with ω hω hlim
  rw [hasSum_iff_tendsto_nat_of_nonneg hω, ← tendsto_add_atTop_iff_nat 1]
  simp_rw [sum_increment]
  exact hlim

/-- The infinite positive decomposition. Integrability of the weighted
terminal vector suffices, even without deterministic summable caps on
individual increases. This also covers the conditioning step for tests
with a boundary. -/
theorem test_decomposition (hf : Integrable F μ) (hw : Integrable (W • F) μ)
    (ha : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (h0 : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ increment w i ω)
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (W ω))) :
    HasSum (fun i => ∫ ω, increment w i ω • μ[F | ℱ i] ω ∂μ)
      (∫ ω, W ω • F ω ∂μ) := by
  have hs := hasSum_increment h0 hl
  have hm (i) : StronglyMeasurable[ℱ i] (increment w i) :=
    adapted_increment fun j _ => ha j
  have hi (i) : Integrable (increment w i • F) μ := by
    apply hw.mono (((hm i).mono (ℱ.le i)).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    filter_upwards [ae_all_iff.mpr h0, hs] with ω hω hsum
    change ‖increment w i ω • F ω‖ ≤ ‖W ω • F ω‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hω i)]
    exact mul_le_mul_of_nonneg_right
      ((le_hasSum hsum i fun j _ => hω j).trans (le_abs_self _)) (norm_nonneg _)
  have hs' : HasSum (fun i => ∫ ω, increment w i ω • F ω ∂μ)
      (∫ ω, W ω • F ω ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := fun i ω => increment w i ω • F ω)
      (f := fun ω => W ω • F ω) (fun i ω => increment w i ω * ‖F ω‖)
      (fun i => (hi i).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro i
      filter_upwards [h0 i] with ω hω
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω]
    · filter_upwards [hs] with ω hω using (hω.mul_right ‖F ω‖).summable
    · apply hw.norm.congr
      filter_upwards [ae_all_iff.mpr h0, hs] with ω hω hsum
      change ‖W ω • F ω‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hsum.nonneg hω)]
      exact (hsum.mul_right _).tsum_eq.symm
    · filter_upwards [hs] with ω hω using hω.smul_const (F ω)
  exact hs'.congr_fun fun i => (pull_out (ℱ := ℱ) i (hm i) hf (hi i)).symm

private lemma summable_gaps (F : Ω → E) (ℱ : Filtration ℕ m₀) [SigmaFiniteFiltration μ ℱ]
    {B : ℕ → ℝ} (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    {a : ℝ} (ha : a ≤ ‖∫ ω, F ω ∂μ‖) :
    Summable (fun i => B i * ((∫ ω, ‖μ[F | ℱ i] ω‖ ∂μ) - a)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (hB.mul_right ((∫ ω, ‖F ω‖ ∂μ) - a))
  · intro i
    refine mul_nonneg (hB0 i) (sub_nonneg.mpr (ha.trans ?_))
    have hz := norm_integral_le_integral_norm (μ := μ) μ[F | ℱ i]
    rwa [integral_condExp (ℱ.le i)] at hz
  · intro i
    exact mul_le_mul_of_nonneg_left (sub_le_sub (integral_norm_condExp_le F) le_rfl) (hB0 i)

private lemma gap_bound (hf : Integrable F μ)
    (ha : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (W ω)))
    {B : ℕ → ℝ} (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (hb : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ increment w i ω ∧ increment w i ω ≤ B i)
    {e : E} (he : ‖e‖ ≤ 1) :
    gap e (∫ ω, W ω • F ω ∂μ) ≤
      ∑' i, B i * ((∫ ω, ‖μ[F | ℱ i] ω‖ ∂μ) - ⟪e, ∫ ω, F ω ∂μ⟫_ℝ) := by
  have h0 (i) := (hb i).mono fun _ h => h.1
  have hw : Integrable (W • F) μ := by
    apply hf.bdd_smul (∑' i, B i)
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun i => ((ha i).mono (ℱ.le i)).aestronglyMeasurable) hl)
    filter_upwards [ae_all_iff.mpr hb, hasSum_increment h0 hl] with ω hω hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.nonneg (fun i => (hω i).1))]
    exact hasSum_le (fun i => (hω i).2) hs hB.hasSum
  have hv := (test_decomposition hf hw ha h0 hl).tendsto_sum_nat
  have hs := summable_gaps F ℱ hB hB0 (sub_nonneg.mp (gap_nonneg he (∫ ω, F ω ∂μ)))
  refine le_of_tendsto_of_tendsto
    (hv.norm.sub ((tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) hv))
    hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  refine (gap_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hc : StronglyMeasurable[ℱ i] (increment w i) :=
    adapted_increment fun j _ => ha j
  have hz : Integrable μ[F | ℱ i] μ := integrable_condExp
  have ht := weighted_gap he hz (hc.mono (ℱ.le i)).aestronglyMeasurable (hb i)
  rwa [integral_condExp (ℱ.le i)] at ht

/-- Infinite directional estimate for summable deterministic caps.
The direction supports the norm at the mean, including when the mean is zero. -/
theorem positive_test (hf : Integrable F μ)
    (ha : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (W ω)))
    {B : ℕ → ℝ} (hB : Summable B) (hB0 : ∀ i, 0 ≤ B i)
    (hb : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ increment w i ω ∧ increment w i ω ≤ B i)
    {e : E} (he : ‖e‖ ≤ 1) (heF : ⟪e, ∫ ω, F ω ∂μ⟫_ℝ = ‖∫ ω, F ω ∂μ‖) :
    0 ≤ gap e (∫ ω, W ω • F ω ∂μ) ∧
    gap e (∫ ω, W ω • F ω ∂μ) ≤
      ∑' i, B i * ((∫ ω, ‖μ[F | ℱ i] ω‖ ∂μ) - ‖∫ ω, F ω ∂μ‖) := by
  refine ⟨gap_nonneg he _, ?_⟩
  have h := gap_bound hf ha hl hB hB0 hb he
  rwa [heF] at h

omit [CompleteSpace E] in
private lemma transverse {e : E} (he : ‖e‖ = 1) (v : E) :
    ‖v - ⟪e, v⟫_ℝ • e‖ ^ 2 ≤ 2 * ‖v‖ * gap e v := by
  unfold gap
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v e, norm_smul, he,
    mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith only [sq_nonneg (‖v‖ - ⟪v, e⟫_ℝ)]

/-- Geometric gap with a possibly nontrivial initial sigma-algebra.
This lets the first step include all the increments through the delay. -/
theorem dyadic_test (hf : Integrable F μ)
    (ha : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (W ω)))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ increment w i ω ∧ increment w i ω ≤ C * (1/2 : ℝ)^(i+1))
    {e : E} (he : ‖e‖ = 1) (heF : ⟪e, ∫ ω, F ω ∂μ⟫_ℝ = ‖∫ ω, F ω ∂μ‖) :
    let V := ∫ ω, W ω • F ω ∂μ
    let M := ‖∫ ω, F ω ∂μ‖
    let Δ := ∑' i : ℕ, (1/2 : ℝ)^(i+1) * ((∫ ω, ‖μ[F | ℱ i] ω‖ ∂μ) - M)
    0 ≤ Δ ∧ ‖V‖ ≤ C * (M + Δ) ∧
      0 ≤ gap e V ∧ gap e V ≤ C * Δ ∧
      ‖V - ⟪e, V⟫_ℝ • e‖ ^ 2 ≤ 2 * ‖V‖ * (C * Δ) := by
  intro V M Δ
  let L (i : ℕ) := ∫ ω, ‖μ[F | ℱ i] ω‖ ∂μ
  have hL (i : ℕ) : M ≤ L i := by
    have h := norm_integral_le_integral_norm (μ := μ) μ[F | ℱ i]
    rw [integral_condExp (ℱ.le i)] at h
    exact h
  have hgeo : HasSum (fun i : ℕ => (1/2 : ℝ)^(i+1)) 1 := by
    simpa [pow_succ] using hasSum_geometric_two.mul_right (1/2 : ℝ)
  have hq (i : ℕ) : 0 ≤ (1/2 : ℝ)^(i+1) := pow_nonneg (by norm_num) _
  have hd : HasSum (fun i : ℕ => (1/2 : ℝ)^(i+1) * (L i - M)) Δ :=
    (summable_gaps F ℱ hgeo.summable hq le_rfl).hasSum
  have hlen : HasSum (fun i : ℕ => (1/2 : ℝ)^(i+1) * L i) (M + Δ) := by
    have ht := (hgeo.mul_right M).add hd
    rw [one_mul] at ht
    exact ht.congr_fun fun i => by rw [← mul_add, add_sub_cancel]
  have hB := hgeo.summable.mul_left C
  have hB0 (i : ℕ) := mul_nonneg hC (hq i)
  have hnorm : ‖V‖ ≤ C * (M + Δ) := by
    have h := gap_bound hf ha hl hB hB0 hb (e := 0) (by simp)
    simp only [gap, inner_zero_left, sub_zero, mul_assoc] at h
    rw [← (hlen.mul_left C).tsum_eq]
    exact h
  obtain ⟨hn, hg⟩ := positive_test hf ha hl hB hB0 hb he.le heF
  have hgap : gap e V ≤ C * Δ := by
    simp only [mul_assoc] at hg
    rw [← (hd.mul_left C).tsum_eq]
    exact hg
  exact ⟨hd.nonneg fun i => mul_nonneg (hq i) (sub_nonneg.mpr (hL i)), hnorm, hn, hgap,
    (transverse he V).trans (mul_le_mul_of_nonneg_left hgap
      (mul_nonneg (by norm_num) (norm_nonneg V)))⟩

/-- Group the initial part of the adapted test into the value w d,
then use geometric caps for each later increment. The delay d is arbitrary. -/
theorem delayed_test (hf : Integrable F μ) (d : ℕ)
    (ha : ∀ i, StronglyMeasurable[ℱ i] (w i))
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n => w n ω) atTop (𝓝 (W ω)))
    {C : ℝ} (hC : 0 ≤ C)
    (hinit : ∀ᵐ ω ∂μ, 0 ≤ w d ω ∧ w d ω ≤ C * (1/2 : ℝ))
    (hb : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ increment w (d+i+1) ω ∧
       increment w (d+i+1) ω ≤ C * (1/2 : ℝ)^(i+2))
    {e : E} (he : ‖e‖ = 1) (heF : ⟪e, ∫ ω, F ω ∂μ⟫_ℝ = ‖∫ ω, F ω ∂μ‖) :
    let V := ∫ ω, W ω • F ω ∂μ
    let M := ‖∫ ω, F ω ∂μ‖
    let Δ := ∑' i : ℕ, (1/2 : ℝ)^(i+1) * ((∫ ω, ‖μ[F | ℱ (d+i)] ω‖ ∂μ) - M)
    0 ≤ Δ ∧ ‖V‖ ≤ C * (M + Δ) ∧
      0 ≤ gap e V ∧ gap e V ≤ C * Δ ∧
      ‖V - ⟪e, V⟫_ℝ • e‖ ^ 2 ≤ 2 * ‖V‖ * (C * Δ) := by
  let 𝒢 : Filtration ℕ m₀ := ⟨fun i => ℱ (d+i),
    fun _ _ h => ℱ.mono (Nat.add_le_add_left h d), fun i => ℱ.le (d+i)⟩
  let : SigmaFiniteFiltration μ 𝒢 :=
    ⟨fun i => sigmaFinite_of_sigmaFiniteFiltration μ ℱ (d+i)⟩
  apply dyadic_test (ℱ := 𝒢) (w := fun i => w (d+i)) hf (fun i => ha _) _ hC _ he heF
  · filter_upwards [hl] with ω hω
    exact hω.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i d) tendsto_id)
  · intro i
    cases i with
    | zero => simpa [increment] using hinit
    | succ i => exact hb i

end PositiveTests

#print axioms PositiveTests.test_decomposition_fin
#print axioms PositiveTests.positive_test_fin
#print axioms PositiveTests.test_decomposition
#print axioms PositiveTests.positive_test
#print axioms PositiveTests.dyadic_test
#print axioms PositiveTests.delayed_test
