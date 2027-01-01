import Projection
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Lipschitz Bellman infimum and gluing step. T is the family of
E-valued test fields (in the paper, images under J). The box approximation
is a separate hypothesis about T. No tiling or rescaling of jets is assumed
to have been verified by this module. -/
open MeasureTheory Filter Topology
noncomputable section
namespace Reduction
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

structure EnvelopeData (μ : Measure Ω) (T : Set (Ω → E)) (V : E → ℝ) (K : ℝ) : Prop where
  zero : (0 : Ω → E) ∈ T
  integrable : ∀ u ∈ T, Integrable u μ
  smul : ∀ s : ℝ, 0 ≤ s → ∀ u ∈ T, s • u ∈ T
  nonneg : 0 ≤ K
  regular : Regular V K
  mean : ∀ u ∈ T, 0 ≤ ∫ ω, V (u ω) ∂μ

def envelope (μ : Measure Ω) (T : Set (Ω → E)) (V : E → ℝ) (x : E) : ℝ :=
  ⨅ u : T, ∫ ω, V (x + u.val ω) ∂μ

variable {μ : Measure Ω} {T : Set (Ω → E)} {V : E → ℝ} {K : ℝ}

/-- The test condition on each real-valued observable of the fields. -/
def LipBound (F : E → ℝ) (K : ℝ) : Prop := ∀ y z, |F y - F z| ≤ K * ‖y-z‖

omit [NormedSpace ℝ E] in
/-- The integrals in the approximation hypothesis are defined even if the
observable does not vanish at zero. -/
theorem LipBound.integrable_shift [IsFiniteMeasure μ] (h : LipBound V K) (hk : 0 ≤ K)
    {u : Ω → E} (hu : Integrable u μ) (x : E) :
    Integrable (fun ω => V (x + u ω)) μ := by
  let F : E → ℝ := fun z => V z - V 0
  have lip : LipschitzWith ⟨K,hk⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,dist_eq_norm]
    simp only [F,sub_sub_sub_cancel_right]
    exact h _ _
  have shift : Integrable (fun ω => x + u ω) μ := (integrable_const x).add hu
  have int := memLp_one_iff_integrable.mp
    (lip.comp_memLp (show F 0 = 0 by simp [F]) (memLp_one_iff_integrable.mpr shift))
  have total : Integrable (fun ω => V (x + u ω) - V 0 + V 0) μ :=
    int.add (integrable_const (V 0))
  simpa only [sub_add_cancel] using total

theorem Regular.integrable_shift [IsFiniteMeasure μ] (h : Regular V K) (hk : 0 ≤ K)
    {u : Ω → E} (hu : Integrable u μ) (x : E) :
    Integrable (fun ω => V (x + u ω)) μ := by
  exact LipBound.integrable_shift h.lip hk hu x

/-- Every competitor has the same Lipschitz bound as V. -/
theorem competitor_lip [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K)
    (u : T) (x y : E) :
    |(∫ ω, V (x + u.val ω) ∂μ) - ∫ ω, V (y + u.val ω) ∂μ| ≤ K * ‖x-y‖ := by
  have int := h.regular.integrable_shift h.nonneg (h.integrable _ u.property)
  rw [← integral_sub (int x) (int y),← Real.norm_eq_abs]
  have est : ∀ᵐ ω ∂μ, ‖V (x + u.val ω) - V (y + u.val ω)‖ ≤ K * ‖x-y‖ := by
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    simpa only [add_sub_add_right_eq_sub] using h.regular.lip (x + u.val ω) (y + u.val ω)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const est

theorem competitor_lower [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K)
    (x : E) (u : T) :
    -(K * ‖x‖) ≤ ∫ ω, V (x + u.val ω) ∂μ := by
  have lo := (abs_le.mp (competitor_lip h u x 0)).1
  simp only [zero_add,sub_zero] at lo
  linarith only [lo,h.mean _ u.property]

theorem envelope_bddBelow [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K) (x : E) :
    BddBelow (Set.range (fun u : T => ∫ ω, V (x + u.val ω) ∂μ)) := by
  refine ⟨-(K * ‖x‖),?_⟩
  rintro _ ⟨u,rfl⟩
  exact competitor_lower h x u

theorem envelope_le [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K) (x : E) (u : T) :
    envelope μ T V x ≤ ∫ ω, V (x + u.val ω) ∂μ :=
  ciInf_le (envelope_bddBelow h x) u

theorem envelope_lower [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K) (x : E) :
    -(K * ‖x‖) ≤ envelope μ T V x := by
  let _ : Nonempty T := ⟨⟨0,h.zero⟩⟩
  exact le_ciInf (competitor_lower h x)

theorem envelope_minorant [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K) (x : E) :
    envelope μ T V x ≤ V x := by
  simpa only [Pi.zero_apply,add_zero,integral_const,probReal_univ,one_smul] using
    envelope_le h x ⟨0,h.zero⟩

theorem envelope_zero [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K) :
    envelope μ T V 0 = 0 := by
  exact le_antisymm ((envelope_minorant h 0).trans_eq (at_zero h.regular))
    (by simpa using envelope_lower h 0)

/-- No attainment of the infimum is required. -/
theorem near_competitor (h : EnvelopeData μ T V K) (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : T, (∫ ω, V (x + u.val ω) ∂μ) < envelope μ T V x + ε := by
  let _ : Nonempty T := ⟨⟨0,h.zero⟩⟩
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right (envelope μ T V x) hε)

private theorem smul_upper [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K)
    (s : ℝ) (hs : 0 ≤ s) (x : E) :
    envelope μ T V (s • x) ≤ s * envelope μ T V x := by
  let _ : Nonempty T := ⟨⟨0,h.zero⟩⟩
  conv_rhs => rw [envelope,Real.mul_iInf_of_nonneg hs]
  apply le_ciInf
  intro u
  have le := envelope_le h (s • x) ⟨s • u.val,h.smul s hs _ u.property⟩
  simpa only [Pi.smul_apply,← smul_add,h.regular.hom s hs,integral_const_mul] using le

theorem regular_envelope [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K) :
    Regular (envelope μ T V) K := by
  constructor
  · have step (x y : E) : envelope μ T V x - K * ‖x-y‖ ≤ envelope μ T V y := by
      let _ : Nonempty T := ⟨⟨0,h.zero⟩⟩
      apply le_ciInf
      intro u
      linarith only [envelope_le h x u,(abs_le.mp (competitor_lip h u x y)).2]
    intro x y
    have a := step y x
    rw [norm_sub_rev] at a
    exact abs_le.mpr ⟨by linarith only [a],by linarith only [step x y]⟩
  intro s hs x
  apply le_antisymm (smul_upper h s hs x)
  rcases hs.eq_or_lt with z | pos
  · subst s
    rw [zero_smul,zero_mul,envelope_zero h]
  have rev := smul_upper h s⁻¹ (inv_nonneg.mpr hs) (s • x)
  rw [inv_smul_smul₀ pos.ne'] at rev
  simpa only [mul_inv_cancel_left₀ pos.ne'] using mul_le_mul_of_nonneg_left rev hs

/-- Finite box approximation for one background field g. The shifts and
masses are fixed before choosing the competitors. After the choice, one
pasted field works simultaneously for all K-Lipschitz observables. Both
errors allow for uncovered mass as well as the oscillation of g. -/
def BoxApproximation (μ : Measure Ω) (T : Set (Ω → E)) (K : ℝ) (g : Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ a : Fin n → E, ∃ m : Fin n → ℝ,
    (∀ i, 0 ≤ m i) ∧ (∑ i, m i) ≤ 1 ∧
    (∀ u : Fin n → T, ∃ v : T, ∀ F : E → ℝ, LipBound F K →
      |(∫ ω, F (v.val ω) ∂μ) - ∑ i, m i * ∫ ω, F (a i + (u i).val ω) ∂μ| ≤
        ε * (K + |F 0|)) ∧
    (∀ F : E → ℝ, LipBound F K →
      |(∫ ω, F (g ω) ∂μ) - ∑ i, m i * F (a i)| ≤ ε * (K + |F 0|))

private theorem shifted_lip (h : Regular V K) (x : E) :
    LipBound (fun y => V (x+y)) K := by
  intro y z
  simpa only [add_sub_add_left_eq_sub] using h.lip (x+y) (x+z)

theorem integrable_envelope [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K)
    (g : T) (x : E) : Integrable (fun ω => envelope μ T V (x + g.val ω)) μ :=
  (regular_envelope h).integrable_shift h.nonneg (h.integrable _ g.property) x

/-- Quantitative bound prior to taking the limit. The three contributions
come from near-minimisation, pasting against translated V and freezing
against the translated envelope. -/
theorem envelope_gluing_estimate [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K)
    (g : T) (boxes : BoxApproximation μ T K g.val) (x : E) {ε : ℝ} (hε : 0 < ε) :
    envelope μ T V x ≤ (∫ ω, envelope μ T V (x + g.val ω) ∂μ) +
      ε * (1 + (K + |V x|) + (K + |envelope μ T V x|)) := by
  obtain ⟨n,a,m,pos,total,paste,freeze⟩ := boxes ε hε
  have near (i : Fin n) := near_competitor h (x + a i) hε
  let u : Fin n → T := fun i => Classical.choose (near i)
  have cmp : (∑ i, m i * ∫ ω, V (x + a i + (u i).val ω) ∂μ) ≤
      (∑ i, m i * envelope μ T V (x + a i)) + ε := by
    calc
      _ ≤ ∑ i, m i * (envelope μ T V (x + a i) + ε) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (Classical.choose_spec (near i)).le (pos i)
      _ = (∑ i, m i * envelope μ T V (x + a i)) + (∑ i, m i) * ε := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left hε.le total)
  obtain ⟨v,hv⟩ := paste u
  have glued := (abs_le.mp (hv _ (shifted_lip h.regular x))).2
  have frozen := (abs_le.mp (freeze _ (shifted_lip (regular_envelope h) x))).1
  simp only [add_zero,← add_assoc x] at glued
  simp only [add_zero] at frozen
  linarith only [envelope_le h x v,glued,frozen,cmp]

/-- Bellman gluing inequality conditional on the box approximation. -/
theorem envelope_gluing [IsProbabilityMeasure μ] (h : EnvelopeData μ T V K)
    (g : T) (boxes : BoxApproximation μ T K g.val) (x : E) :
    envelope μ T V x ≤ ∫ ω, envelope μ T V (x + g.val ω) ∂μ := by
  let c := 1 + (K + |V x|) + (K + |envelope μ T V x|)
  have hc : 0 < c := by
    have hk := h.nonneg
    unfold c
    positivity
  apply le_of_forall_pos_le_add
  intro δ hδ
  have est := envelope_gluing_estimate h g boxes x (div_pos hδ hc)
  rw [div_mul_cancel₀ δ hc.ne'] at est
  exact est

end Reduction
#print axioms Reduction.LipBound.integrable_shift
#print axioms Reduction.regular_envelope
#print axioms Reduction.envelope_zero
#print axioms Reduction.near_competitor
#print axioms Reduction.envelope_gluing
