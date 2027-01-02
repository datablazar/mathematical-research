import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
set_option autoImplicit false

/-- After division by the mass, the ideal components are 1 and 1+u. -/
theorem Spatial.attainment (f g : ℝ → ℝ) (h : ℝ) (hh : 0 < h) (hs : h ≤ 1)
    (hf : ContinuousOn f (Set.Icc (-h) h)) (hg : ContinuousOn g (Set.Icc (-h) h))
    (err : ∀ u ∈ Set.Icc (-h) h, |f u - 1| ≤ h/4 ∧ |g u - (1+u)| ≤ h/4) :
    ∃ u ∈ Set.Icc (-h) h, f u = g u ∧ 3/4 ≤ f u := by
  have hl : -h ≤ h := by linarith
  have bounds : (0:ℝ) ∈ Set.Icc ((g-f) (-h)) ((g-f) h) := by
    obtain ⟨lf,lg⟩ := err _ (Set.left_mem_Icc.mpr hl)
    obtain ⟨rf,rg⟩ := err _ (Set.right_mem_Icc.mpr hl)
    simp only [Set.mem_Icc, Pi.sub_apply]
    constructor <;> linarith [abs_le.mp lf,abs_le.mp lg,abs_le.mp rf,abs_le.mp rg]
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hl (hg.sub hf) bounds
  rw [Pi.sub_apply,sub_eq_zero] at he
  exact ⟨u,hu,he.symm,by linarith [abs_le.mp (err u hu).1]⟩
