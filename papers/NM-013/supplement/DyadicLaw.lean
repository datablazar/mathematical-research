import Series
import VectorLine

/-! The common coordinate law in the lower example. One factor of the
starting density is strictly positive and continuous. The second factor
is arbitrary. Only a first moment of their convolution is needed. -/
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {q γ η : Measure ℝ} [IsProbabilityMeasure γ] [IsProbabilityMeasure η]
  {f : ℝ → ℝ}

theorem dyadic_local (hx : ∀ n, MeasurePreserving (X n) P q)
    (hi : Integrable id q) (ind : iIndepFun X P) (law : q = γ.conv η)
    (hγ : γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ LocalMass (P.map (dyadic X)) c := by
  obtain ⟨ν,inst,e⟩ := dyadic_split hx hi ind
  rw [e,law,Measure.conv_assoc]
  exact localMass_conv (ν := η.conv ν) hγ hf hp

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {k : ι → ℤ}
  {w : ι → ℕ} {Λ : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {v : H} {W : H → ℝ}

/-- A single positive constant works for every Fejér order. -/
theorem dyadic_log (hx : ∀ n, MeasurePreserving (X n) P q)
    (hi : Integrable id q) (ind : iIndepFun X P) (law : q = γ.conv η)
    (hγ : γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hl : ∀ i, w i ≤ Λ)
    (hv : ‖v‖ = 1) (hW : 0 < W v) (b : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℕ, 4 ≤ M →
      (∫ x, ‖lineField M k v x‖ ∂iid ι circle) = 1 ∧
      A * log ((M:ℝ)/4) ≤
        ∫ x, observedMax (P.map (dyadic X)) w W b (lineField M k v) x ∂iid ι circle := by
  let μ := P.map (dyadic X)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_dyadic (fun n => (hx n).measurable)).aemeasurable).2 inferInstance
  obtain ⟨c,hc,mass⟩ := dyadic_local hx hi ind law hγ hf hp
  have ap := box_pos (μ := μ) (d := Fintype.card ι) Fintype.card_pos hc mass
  refine ⟨W v ^ b * (boxProbability μ (Fintype.card ι) * c / (2:ℝ)^Λ / (2*π)),
    by positivity, ?_⟩
  intro M hm
  obtain ⟨one,_,lower⟩ := weighted_mass (μ := μ) hk hw hl hm hv hW b hc mass
  refine ⟨one, le_trans (le_of_eq ?_) lower⟩
  ring

end Concentration
#print axioms Concentration.dyadic_local
#print axioms Concentration.dyadic_log
