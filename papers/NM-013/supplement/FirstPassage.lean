import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open MeasureTheory

/-- First passage with a small terminal half moment. -/
theorem Cone.height {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m}
    {H : ℕ → Ω → ℝ} (mart : Martingale H ℱ μ) (n : ℕ) (T : ℝ)
    (hT : 1 < T) (start : ∀ w, H 0 w = 1)
    (nn : ∀ i w, 0 ≤ H i w) (growth : ∀ i w, H (i+1) w ≤ 3/2 * H i w)
    (hi : Integrable (fun w => Real.sqrt (H n w)) μ)
    (small : Real.sqrt T * (∫ w, Real.sqrt (H n w) ∂μ) ≤ 1/4) :
    let A := {w | ∃ i ≤ n, T ≤ H i w}
    1/(2*T) ≤ μ.real A ∧ μ.real A ≤ 1/T := by
  let E (k : ℕ) := {w | ∃ i ≤ k, T ≤ H i w}
  have me (k : ℕ) : MeasurableSet[ℱ k] (E k) := by
    let _ : MeasurableSpace Ω := ℱ k
    have he : E k = ⋃ i, ⋃ _ : i ≤ k, {w | T ≤ H i w} := by ext w; simp [E]
    rw [he]
    refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hik => ?_
    exact measurableSet_le measurable_const
      ((mart.stronglyMeasurable i).mono (ℱ.mono hik)).measurable
  have ma (k : ℕ) : MeasurableSet (E k) := ℱ.le k _ (me k)
  have bounds (k : ℕ) :
      T * μ.real (E k) ≤ ∫ w in E k, H k w ∂μ ∧
      (∫ w in E k, H k w ∂μ) ≤ 3/2 * T * μ.real (E k) := by
    induction k with
    | zero =>
      have h : E 0 = ∅ := by ext w; simp [E, start, hT.not_ge]
      simp [h]
    | succ k ih =>
      have sub : E k ⊆ E (k+1) := by
        rintro w ⟨i, h, hi'⟩
        exact ⟨i, h.trans k.le_succ, hi'⟩
      let B := E (k+1) \ E k
      have mb : MeasurableSet B := (ma (k+1)).diff (ma k)
      have localB (w : Ω) (hw : w ∈ B) : T ≤ H (k+1) w ∧ H (k+1) w ≤ 3/2 * T := by
        obtain ⟨⟨i, h, h'⟩, prev⟩ := hw
        have he : i = k+1 := h.eq_or_lt.resolve_right
          (fun hlt => prev ⟨i, Nat.le_of_lt_succ hlt, h'⟩)
        have ht : H k w < T := lt_of_not_ge (fun t => prev ⟨k, le_rfl, t⟩)
        exact ⟨he ▸ h', by linarith [growth k w]⟩
      have lo := setIntegral_mono_on (integrableOn_const (μ := μ) (s := B) (C := T))
        (mart.integrable (k+1)).integrableOn mb (fun w hw => (localB w hw).1)
      have up := setIntegral_mono_on (mart.integrable (k+1)).integrableOn
        (integrableOn_const (μ := μ) (s := B) (C := (3:ℝ)/2*T)) mb (fun w hw => (localB w hw).2)
      dsimp only [B] at lo up
      rw [setIntegral_const, smul_eq_mul, measureReal_sdiff sub (ma k),
          setIntegral_sdiff (ma k) (mart.integrable _).integrableOn sub,
          ← mart.setIntegral_eq k.le_succ (me k)] at lo up
      constructor <;> linarith only [lo, up, ih.1, ih.2]
  have mass : (∫ w, H n w ∂μ) = 1 := by
    have h := mart.setIntegral_eq (Nat.zero_le n) (MeasurableSet.univ (α := Ω))
    simpa [start] using h.symm
  have missed : (∫ w in (E n)ᶜ, H n w ∂μ) ≤ 1/4 := by
    have ci := hi.const_mul (Real.sqrt T)
    calc
      _ ≤ ∫ w in (E n)ᶜ, Real.sqrt T * Real.sqrt (H n w) ∂μ := by
        refine setIntegral_mono_on (mart.integrable _).integrableOn ci.integrableOn
          (ma n).compl ?_
        intro w hw
        have ht : H n w ≤ T := le_of_not_ge (fun t => hw ⟨n, le_rfl, t⟩)
        simpa [Real.mul_self_sqrt (nn n w)] using
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht) (Real.sqrt_nonneg (H n w))
      _ ≤ ∫ w, Real.sqrt T * Real.sqrt (H n w) ∂μ :=
          setIntegral_le_integral ci (Filter.Eventually.of_forall fun w =>
            mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ ≤ 1/4 := by rw [integral_const_mul]; exact small
  have p : 0 < T := by linarith
  have cap := setIntegral_le_integral (s := E n) (mart.integrable n)
    (Filter.Eventually.of_forall (nn n))
  obtain ⟨lo,up⟩ := bounds n
  have total := integral_add_compl (ma n) (mart.integrable n)
  change 1/(2*T) ≤ μ.real (E n) ∧ μ.real (E n) ≤ 1/T
  rw [div_le_iff₀ (by positivity), le_div_iff₀ p]
  constructor <;> linarith
