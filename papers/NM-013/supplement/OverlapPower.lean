import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A single overlap bound for submartingales. In the power application,
P and N are already the powers. The only charges beyond the initial
overlap are the increases in their two full integrals. -/

open MeasureTheory
noncomputable section
namespace OverlapPower
variable {Ω : Type*}

/-- The first comparison can already succeed at time zero. -/
def hit (P N : ℕ → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ j ≤ n, P j ω ≤ N j ω}

private def capital (P N : ℕ → Ω → ℝ) (A : Set Ω) (n : ℕ) : Ω → ℝ :=
  A.indicator (P n) + Aᶜ.indicator (N n)

variable {P N : ℕ → Ω → ℝ}

private lemma switch_le (i : ℕ) (ω : Ω) :
    capital P N (hit P N (i+1)) (i+1) ω ≤ capital P N (hit P N i) (i+1) ω := by
  by_cases prev : ω ∈ hit P N i
  · have next : ω ∈ hit P N (i+1) := by
      obtain ⟨j, hj, h⟩ := prev
      exact ⟨j, hj.trans i.le_succ, h⟩
    simp [capital, prev, next]
  by_cases next : ω ∈ hit P N (i+1)
  · have hnow : P (i+1) ω ≤ N (i+1) ω := by
      obtain ⟨j, hj, h⟩ := next
      rcases hj.eq_or_lt with rfl | hlt
      · exact h
      · exact (prev ⟨j, Nat.le_of_lt_succ hlt, h⟩).elim
    simpa [capital, prev, next] using hnow
  · simp [capital, prev, next]

variable {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}

theorem hit_measurable (hP : Submartingale P ℱ μ) (hN : Submartingale N ℱ μ) (n : ℕ) :
    MeasurableSet[ℱ n] (hit P N n) := by
  let _ : MeasurableSpace Ω := ℱ n
  have he : hit P N n = ⋃ j, ⋃ _ : j ≤ n, {ω | P j ω ≤ N j ω} := by
    ext ω
    simp [hit]
  rw [he]
  refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ?_
  exact measurableSet_le ((hP.stronglyMeasurable j).mono (ℱ.mono hj)).measurable
    ((hN.stronglyMeasurable j).mono (ℱ.mono hj)).measurable

private lemma cap_integ (hP : Submartingale P ℱ μ) (hN : Submartingale N ℱ μ)
    {A : Set Ω} (h : MeasurableSet A) (j : ℕ) : Integrable (capital P N A j) μ :=
  ((hP.integrable j).indicator h).add ((hN.integrable j).indicator h.compl)

private lemma cap_eq (hP : Submartingale P ℱ μ) (hN : Submartingale N ℱ μ)
    {A : Set Ω} (h : MeasurableSet A) (j : ℕ) :
    (∫ ω, capital P N A j ω ∂μ) = (∫ ω in A, P j ω ∂μ) + ∫ ω in Aᶜ, N j ω ∂μ := by
  simp only [capital, Pi.add_apply]
  rw [integral_add ((hP.integrable j).indicator h) ((hN.integrable j).indicator h.compl),
    integral_indicator h, integral_indicator h.compl]

variable [SigmaFiniteFiltration μ ℱ]

/-- Keeping both terminal pieces removes all sign assumptions. On each step
the two discarded pieces have nonnegative drift on the old partition. -/
theorem overlap_add_compl (hP : Submartingale P ℱ μ) (hN : Submartingale N ℱ μ) (n : ℕ) :
    (∫ ω in hit P N n, P n ω ∂μ) + (∫ ω in (hit P N n)ᶜ, N n ω ∂μ) ≤
      (∫ ω, min (P 0 ω) (N 0 ω) ∂μ) + ((∫ ω, P n ω ∂μ) - ∫ ω, P 0 ω ∂μ) +
        ((∫ ω, N n ω ∂μ) - ∫ ω, N 0 ω ∂μ) := by
  induction n with
  | zero =>
    rw [← cap_eq hP hN (ℱ.le 0 _ (hit_measurable hP hN 0)), sub_self, sub_self,
      add_zero, add_zero]
    apply le_of_eq
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro ω
    by_cases h : P 0 ω ≤ N 0 ω
    · have hm : ω ∈ hit P N 0 := ⟨0, le_rfl, h⟩
      simp [capital, hm, min_eq_left h]
    · have hm : ω ∉ hit P N 0 := by simpa [hit] using h
      simp [capital, hm, min_eq_right (le_of_not_ge h)]
  | succ i ih =>
    have ma := hit_measurable hP hN i
    have mb := ℱ.le i _ ma
    have mc := ℱ.le (i+1) _ (hit_measurable hP hN (i+1))
    have step := integral_mono (cap_integ hP hN mc (i+1))
      (cap_integ hP hN mb (i+1)) (switch_le i)
    rw [cap_eq hP hN mc, cap_eq hP hN mb] at step
    linarith only [ih, step, hP.setIntegral_le i.le_succ ma.compl, hN.setIntegral_le i.le_succ ma,
      integral_add_compl mb (hP.integrable i), integral_add_compl mb (hP.integrable (i+1)),
      integral_add_compl mb (hN.integrable i), integral_add_compl mb (hN.integrable (i+1))]

/-- An arbitrary number of comparisons costs at most the initial overlap
and the two total drifts. Only N off the hit event needs to be nonnegative. -/
theorem overlap (hP : Submartingale P ℱ μ) (hN : Submartingale N ℱ μ)
    (n : ℕ) (hn : ∀ᵐ ω ∂μ, ω ∉ hit P N n → 0 ≤ N n ω) :
    (∫ ω in hit P N n, P n ω ∂μ) ≤
      (∫ ω, min (P 0 ω) (N 0 ω) ∂μ) + ((∫ ω, P n ω ∂μ) - ∫ ω, P 0 ω ∂μ) +
        ((∫ ω, N n ω ∂μ) - ∫ ω, N 0 ω ∂μ) := by
  have ma := ℱ.le n _ (hit_measurable hP hN n)
  refine le_trans (le_add_of_nonneg_right ?_) (overlap_add_compl hP hN n)
  exact integral_nonneg_of_ae ((ae_restrict_iff' ma.compl).mpr hn)

end OverlapPower
