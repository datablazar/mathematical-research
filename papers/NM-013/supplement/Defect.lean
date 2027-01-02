import Powers
import Mathlib.MeasureTheory.Function.L2Space

/-! A radial defect based at the mean length B. The radial tangent term
integrates to zero and the directional term uses a unit direction e of
the mean vector. The formulation permits any unit direction at zero. -/

open MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace Defect

/-- For a field F, use r = ‖F‖ and s = ⟪e,F⟫. -/
def J (q B r s : ℝ) : ℝ := PowerGaps.gap q r B + B^(q-1) * (r-s)

variable {q B r s : ℝ}

theorem nonneg (hq : 1 ≤ q) (hB : 0 ≤ B) (hr : 0 ≤ r) (hs : s ≤ r) :
    0 ≤ J q B r s :=
  add_nonneg ((mul_nonneg hr (sq_nonneg _)).trans (PowerGaps.radial hq hr hB))
    (mul_nonneg (Real.rpow_nonneg hB _) (sub_nonneg.mpr hs))

private lemma split (hq : 1 ≤ q) (hr : 0 ≤ r) : r^q = r * r^(q-1) := by
  have h := Real.rpow_add_of_nonneg hr zero_le_one (sub_nonneg.mpr hq)
  rwa [show 1+(q-1) = q by ring, Real.rpow_one] at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Averages

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → E} {e : E}

/-- Integrability follows from the first and qth moments. -/
theorem integrable (hF : Integrable F μ) (hpow : Integrable (fun x => ‖F x‖^q) μ)
    (e : E) (B : ℝ) :
    Integrable (fun x => J q B ‖F x‖ ⟪e, F x⟫_ℝ) μ :=
  ((hpow.sub' (integrable_const (B^q))).sub'
    ((hF.norm.sub' (integrable_const B)).const_mul (q * B^(q-1)))).add
    ((hF.norm.sub' (hF.const_inner e)).const_mul (B^(q-1)))

/-- On a probability space the integral of the defect is at most the
power gap. The direction condition includes a zero mean. -/
theorem average [CompleteSpace E] (hq : 1 ≤ q) (hF : Integrable F μ)
    (hpow : Integrable (fun x => ‖F x‖^q) μ) (hB : B = ∫ x, ‖F x‖ ∂μ)
    (he : ‖e‖ = 1) (hdir : (∫ x, F x ∂μ) = ‖∫ x, F x ∂μ‖ • e) :
    (∫ x, J q B ‖F x‖ ⟪e, F x⟫_ℝ ∂μ) ≤
      (∫ x, ‖F x‖^q ∂μ) - ‖∫ x, F x ∂μ‖^q := by
  have hmean : ⟪e, ∫ x, F x ∂μ⟫_ℝ = ‖∫ x, F x ∂μ‖ := by
    calc
      _ = ⟪e, ‖∫ x, F x ∂μ‖ • e⟫_ℝ := congrArg (fun v => ⟪e, v⟫_ℝ) hdir
      _ = _ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  have ha : ‖∫ x, F x ∂μ‖ ≤ B := hB ▸ norm_integral_le_integral_norm F
  have hB0 := (norm_nonneg _).trans ha
  have h1 := hpow.sub' (integrable_const (B^q))
  have h2 := (hF.norm.sub' (integrable_const B)).const_mul (q * B^(q-1))
  have h3 := (hF.norm.sub' (hF.const_inner e)).const_mul (B^(q-1))
  unfold J PowerGaps.gap
  rw [integral_add (h1.sub' h2) h3, integral_sub h1 h2,
      integral_sub hpow (integrable_const _), integral_const_mul, integral_const_mul,
      integral_sub hF.norm (integrable_const _), integral_sub hF.norm (hF.const_inner e),
      integral_inner hF, hmean, integral_const, integral_const, probReal_univ,
      one_smul, one_smul, ← hB, split hq hB0, split hq (norm_nonneg _)]
  linarith only [mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ha (sub_nonneg.mpr hq)) (norm_nonneg (∫ x, F x ∂μ))]

end Averages

/-- Replace the mean length in the radial factor and change the direction
of the test. Only its values at the two unit vectors and their Lipschitz
comparison enter. Writing f = ‖f‖ • v avoids division by a zero length. -/
theorem pointwise {f e v : E} {φ : E → ℝ} {L : ℝ}
    (hq : 1 ≤ q) (hB : 0 ≤ B) (he : ‖e‖ = 1) (hv : ‖v‖ = 1)
    (hf : f = ‖f‖ • v) (hφ : 0 ≤ φ v) (hφ' : φ v ≤ 1)
    (hL : 0 ≤ L) (hlip : |φ e - φ v| ≤ L * ‖e - v‖) :
    B^((q-1)/2) * √‖f‖ * φ e ≤
      ‖f‖^(q/2) * φ v + (1 + 2*L) * √(J q B ‖f‖ ⟪e, f⟫_ℝ) := by
  have hr := norm_nonneg f
  have hs : ⟪e, f⟫_ℝ ≤ ‖f‖ := by simpa [he] using real_inner_le_norm e f
  have hJ := nonneg hq hB hr hs
  have hangle : ‖f‖ - ⟪e, f⟫_ℝ = ‖f‖ * ‖e-v‖^2 / 2 := by
    have hin : ⟪e, f⟫_ℝ = ‖f‖ * ⟪e, v⟫_ℝ := by
      calc
        _ = ⟪e, ‖f‖ • v⟫_ℝ := congrArg (fun z => ⟪e, z⟫_ℝ) hf
        _ = _ := real_inner_smul_right _ _ _
    rw [hin, norm_sub_sq_real, hv, he]
    ring
  have hgap := PowerGaps.radial hq hr hB
  have hgap0 := (mul_nonneg hr (sq_nonneg _)).trans hgap
  have hrad : B^((q-1)/2) * √‖f‖ - ‖f‖^(q/2) ≤ √(J q B ‖f‖ ⟪e, f⟫_ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have heq : ‖f‖^(q/2) = ‖f‖^((q-1)/2) * √‖f‖ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_of_nonneg hr
        (by linarith : 0 ≤ (q-1)/2) (by norm_num : (0:ℝ) ≤ 1/2)]
      congr 1
      ring
    rw [heq, ← sub_mul, mul_pow, Real.sq_sqrt hr, mul_comm, sub_sq_comm]
    exact hgap.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hB _) (sub_nonneg.mpr hs)))
  have hdir : B^((q-1)/2) * √‖f‖ * ‖e-v‖ ≤
      2 * √(J q B ‖f‖ ⟪e, f⟫_ℝ) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have hhalf : (B^((q-1)/2))^2 = B^(q-1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hB, div_mul_cancel₀ _ (by norm_num)]
    rw [mul_pow, mul_pow, hhalf, Real.sq_sqrt hr, mul_pow, Real.sq_sqrt hJ]
    have hpos := mul_nonneg (Real.rpow_nonneg hB (q-1)) (sub_nonneg.mpr hs)
    unfold J
    rw [hangle] at hpos ⊢
    linarith only [hgap0, hpos]
  linarith only [mul_le_mul_of_nonneg_right hrad hφ,
    mul_le_of_le_one_right (Real.sqrt_nonneg (J q B ‖f‖ ⟪e, f⟫_ℝ)) hφ',
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip)
      (mul_nonneg (Real.rpow_nonneg hB ((q-1)/2)) (Real.sqrt_nonneg ‖f‖)),
    mul_le_mul_of_nonneg_left hdir hL]

end Defect
