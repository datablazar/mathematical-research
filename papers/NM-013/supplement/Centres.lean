import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-!
A random translation of the base point and the resulting kernel comparison.
The base group G can be a torus, while displacements in V are still Euclidean.
The nonnegative cost R may depend on the centre and the relative displacement.
The kernel K may depend on the centre but must dominate all tests at that centre.
-/

set_option warningAsError true

open MeasureTheory
open scoped ENNReal

namespace Centres

variable {G V : Type*} [MeasurableSpace G] [MeasurableSpace V]
  [AddCommGroup G] [MeasurableAdd₂ G]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]
  {ν : Measure V}

/-- Under the change of base point a = x + s z, the joint law of (a,z) stays
the product law. The cost can depend on the original x through a - s z. -/
theorem change_centre [IsProbabilityMeasure ν] {s : V → G} (hs : Measurable s)
    {F : G → V → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, ∫⁻ z, F (x + s z) z ∂ν ∂μ) = ∫⁻ a, ∫⁻ z, F a z ∂ν ∂μ := by
  have h : Measurable (Function.uncurry fun x z => F (x + s z) z) :=
    hF.comp ((measurable_fst.add (hs.comp measurable_snd)).prodMk measurable_snd)
  rw [lintegral_lintegral_swap h.aemeasurable, lintegral_lintegral_swap hF.aemeasurable]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun z =>
    lintegral_add_right_eq_self (fun a => F a z) (s z))

variable [AddCommGroup V] [MeasurableAdd₂ V]
  {σ : Measure V} [σ.IsAddRightInvariant] {A L C : ℝ≥0∞}

/-- At a fixed centre the offset density is bounded by L. On the relative
displacements reached by the kernel, the comparison density q is large
enough that L ≤ C q. Only the mass bound A is required of the kernel. -/
theorem envelope {K q : V → ℝ≥0∞} (hν : ν ≤ L • σ)
    (hmass : (∫⁻ u, K u ∂σ) ≤ A)
    (hsupp : ∀ᵐ z ∂ν, ∀ u, K u ≠ 0 → L ≤ C * q (u - z)) (v : V) :
    (∫⁻ z, K (v + z) ∂ν) ≤ C * A * q v := by
  by_cases hv : L ≤ C * q v
  · calc
      _ ≤ ∫⁻ z, K (v + z) ∂(L • σ) := lintegral_mono' hν le_rfl
      _ = L * ∫⁻ u, K u ∂σ := by
        rw [lintegral_smul_measure, smul_eq_mul]
        simp_rw [add_comm v]
        rw [lintegral_add_right_eq_self K v]
      _ ≤ C * q v * A := mul_le_mul' hv hmass
      _ = _ := mul_right_comm _ _ _
  · have hz : (fun z => K (v + z)) =ᵐ[ν] (fun _ => 0) := by
      filter_upwards [hsupp] with z hz
      exact by_contra fun hn => hv (by simpa using hz (v+z) hn)
    rw [lintegral_congr_ae hz, lintegral_zero]
    exact zero_le

/-- Integrated kernel comparison. The variable u is measured from x,
while the argument u - z of the cost is measured from the random centre.
The fixed-centre reference integral can be a gap or a squared difference. -/
theorem integrated [IsProbabilityMeasure ν] [SFinite σ] {s : V → G} (hs : Measurable s)
    {K R : G → V → ℝ≥0∞} {q : V → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hR : Measurable (Function.uncurry R))
    (hq : Measurable q) (hν : ν ≤ L • σ)
    (hmass : ∀ a, (∫⁻ u, K a u ∂σ) ≤ A)
    (hsupp : ∀ a, ∀ᵐ z ∂ν, ∀ u, K a u ≠ 0 → L ≤ C * q (u - z)) :
    (∫⁻ x, ∫⁻ z, ∫⁻ u, K (x + s z) u * R (x + s z) (u - z) ∂σ ∂ν ∂μ) ≤
      C * A * ∫⁻ a, ∫⁻ v, q v * R a v ∂σ ∂μ := by
  let F (a : G) (z : V) := ∫⁻ v, K a (v + z) * R a v ∂σ
  have hF : Measurable (Function.uncurry F) := by
    exact Measurable.lintegral_prod_right'
      (f := fun p : (G × V) × V => K p.1.1 (p.2 + p.1.2) * R p.1.1 p.2)
      ((hK.comp (measurable_fst.fst.prodMk (measurable_snd.add measurable_fst.snd))).mul
        (hR.comp (measurable_fst.fst.prodMk measurable_snd)))
  have shift (a : G) (z : V) :
      (∫⁻ u, K a u * R a (u - z) ∂σ) = F a z := by
    rw [← lintegral_add_right_eq_self (fun u => K a u * R a (u - z)) z]
    simp only [add_sub_cancel_right, F]
  have hQ : Measurable (fun a => ∫⁻ v, q v * R a v ∂σ) :=
    Measurable.lintegral_prod_right' ((hq.comp measurable_snd).mul hR)
  simp_rw [shift]
  rw [change_centre hs hF, ← lintegral_const_mul _ hQ]
  apply lintegral_mono
  intro a
  have h : Measurable (Function.uncurry fun z v => K a (v + z) * R a v) :=
    (hK.of_uncurry_left.comp (measurable_snd.add measurable_fst)).mul
      (hR.of_uncurry_left.comp measurable_snd)
  have hqR : Measurable (fun v => q v * R a v) := hq.mul hR.of_uncurry_left
  dsimp only [F]
  rw [lintegral_lintegral_swap h.aemeasurable,
    ← lintegral_const_mul _ hqR]
  apply lintegral_mono
  intro v
  dsimp only
  have hkv : Measurable (fun z => K a (v + z)) :=
    hK.of_uncurry_left.comp (measurable_const.add measurable_id)
  rw [lintegral_mul_const _ hkv, ← mul_assoc]
  exact mul_le_mul_left (envelope hν (hmass a) (hsupp a) v) _

end Centres
