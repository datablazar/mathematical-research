import Convolution
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! The independent dyadic series defining the displacements in the paper.
The common law has a finite first moment. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → ℝ} {q : Measure ℝ}

def dyadic (X : ℕ → Ω → ℝ) (x : Ω) : ℝ := ∑' n, (1/2:ℝ)^n * X n x

theorem measurable_dyadic (h : ∀ n, Measurable (X n)) : Measurable (dyadic X) :=
  Measurable.tsum (fun n => measurable_const.mul (h n))

theorem dyadic_summable (hx : ∀ n, MeasurePreserving (X n) P q)
    (hi : Integrable id q) : ∀ᵐ x ∂P, Summable (fun n => ‖(1/2:ℝ)^n * X n x‖) := by
  let g (n : ℕ) := (1/2:ℝ)^n • X n
  have hn (n : ℕ) : eLpNorm (g n) 1 P = ENNReal.ofReal ((1/2:ℝ)^n) * eLpNorm id 1 q := by
    unfold g
    rw [eLpNorm_const_smul,Real.eNorm_of_nonneg (by positivity),
      ← eLpNorm_comp_measurePreserving hi.aestronglyMeasurable (hx n)]
    rfl
  apply summable_norm_of_tsum_eLpNorm_ne_top (p := 1) (f := g) le_rfl
  simp_rw [hn]
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (memLp_one_iff_integrable.mpr hi).eLpNorm_ne_top

theorem dyadic_split [IsProbabilityMeasure P] (hx : ∀ n, MeasurePreserving (X n) P q)
    (hi : Integrable id q) (ind : iIndepFun X P) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ P.map (dyadic X) = q.conv ν := by
  let Y (x : Ω) := ∑' n : ℕ, (1/2:ℝ)^(n+1) * X (n+1) x
  have ym : Measurable Y := Measurable.tsum (fun n => measurable_const.mul (hx (n+1)).measurable)
  have e : dyadic X =ᵐ[P] (X 0 + Y) := by
    filter_upwards [dyadic_summable hx hi] with x h
    unfold dyadic
    rw [(Summable.of_norm h).tsum_eq_zero_add]
    simp only [pow_zero,one_mul,Pi.add_apply,Y]
  have sep : Disjoint ({0} : Set ℕ) (Set.Ioi 0) := by simp
  have ip := ind.indepFun_set _ _ sep (fun n => (hx n).measurable)
  let head (x : ({0} : Set ℕ) → ℝ) := x ⟨0,rfl⟩
  let rest (y : Set.Ioi (0:ℕ) → ℝ) := ∑' n : ℕ, (1/2:ℝ)^(n+1) * y ⟨n+1,Nat.succ_pos n⟩
  have hm : Measurable head := measurable_pi_apply _
  have rm : Measurable rest := Measurable.tsum (fun n =>
    measurable_const.mul (measurable_pi_apply (⟨n+1,Nat.succ_pos n⟩ : Set.Ioi (0:ℕ))))
  have independent : IndepFun (X 0) Y P := ip.comp hm rm
  refine ⟨P.map Y,(Measure.isProbabilityMeasure_map_iff ym.aemeasurable).2 inferInstance,?_⟩
  rw [Measure.map_congr e,independent.map_add_eq_map_conv_map (hx 0).measurable ym,(hx 0).map_eq]

end Concentration
#print axioms Concentration.dyadic_summable
#print axioms Concentration.dyadic_split
