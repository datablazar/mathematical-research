import Orders

/-! Pass to one circle from approximating laws. The stated approximation
is exactly the distributional input supplied by the smooth cutoff waves
in the paper. Neither the envelope nor V occurs in this hypothesis. -/
open MeasureTheory Real
noncomputable section
namespace Reduction
variable {ι κ J Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq J] [MeasurableSpace Ω]

def WaveApproximation (μ : Measure Ω) (T : Set (Ω → ι → ℝ)) (K : ℝ)
    (α : ι → κ → ℕ) (row : ι → J) (φ : ι → ℝ) : Prop :=
  ∀ (r : J) (a : ℝ) (ξ : κ → ℝ) (δ : ℝ) (F : (ι → ℝ) → ℝ),
    (∀ x y, |F x - F y| ≤ K * ‖x-y‖) →
    ∀ ε : ℝ, 0 < ε → ∃ g : T,
    |(∫ ω, F (g.val ω) ∂μ) -
        (2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, F (monomial α row φ r a ξ δ θ)| ≤ ε

variable {μ : Measure Ω} {T : Set (Ω → ι → ℝ)} {K : ℝ}
variable {α : ι → κ → ℕ} {row : ι → J} {φ : ι → ℝ} {B : (ι → ℝ) → ℝ}

theorem circle_average (hb : Regular B K)
    (glue : ∀ g : T, ∀ x, B x ≤ ∫ ω, B (x + g.val ω) ∂μ)
    (waves : WaveApproximation μ T K α row φ)
    (r : J) (a : ℝ) (ξ : κ → ℝ) (δ : ℝ) (x : ι → ℝ) :
    2*π*B x ≤ ∫ θ in (0:ℝ)..2*π, B (x + monomial α row φ r a ξ δ θ) := by
  let I := ∫ θ in (0:ℝ)..2*π, B (x + monomial α row φ r a ξ δ θ)
  have pos : 0 < 2*π := by positivity
  suffices h : B x ≤ (2*π)⁻¹*I by
    rw [inv_mul_eq_div] at h
    exact (le_div_iff₀' pos).mp h
  by_contra! bad
  have lip (u v : ι → ℝ) : |B (x+u) - B (x+v)| ≤ K*‖u-v‖ := by
    simpa only [add_sub_add_left_eq_sub] using hb.lip (x+u) (x+v)
  obtain ⟨g,hg⟩ := waves r a ξ δ (fun u => B (x+u)) lip _ (half_pos (sub_pos.mpr bad))
  have h : (∫ ω, B (x + g.val ω) ∂μ) - (2*π)⁻¹*I ≤ (B x-(2*π)⁻¹*I)/2 := (abs_le.mp hg).2
  linarith only [h,glue g x,bad]

theorem circles_of_laws (hK : 0 ≤ K) (hb : Regular B K)
    (glue : ∀ g : T, ∀ x, B x ≤ ∫ ω, B (x + g.val ω) ∂μ)
    (waves : WaveApproximation μ T K α row φ) :
    Circles α row φ B := by
  intro r a ξ δ x
  have pos := circle_average hb glue waves r a ξ δ x
  have neg := circle_average hb glue waves r (-a) ξ δ x
  let W := monomial α row φ r a ξ δ
  have eq (θ : ℝ) : monomial α row φ r (-a) ξ δ θ = -W θ := by
    ext j
    simp only [W,monomial,Pi.neg_apply,neg_mul]
    split <;> simp
  simp only [eq, ← sub_eq_add_neg] at neg
  have cont : Continuous W := by
    apply continuous_pi
    intro i
    simp only [W,monomial]
    split <;> fun_prop
  have cb := hb.continuous hK
  have plus : Continuous (fun θ => B (x + W θ)) := by fun_prop
  have minus : Continuous (fun θ => B (x - W θ)) := by fun_prop
  change 0 ≤ ∫ θ in (0:ℝ)..2*π, B (x+W θ)+B (x-W θ)-2*B x
  have sum : Continuous (fun θ => B (x+W θ)+B (x-W θ)) := plus.add minus
  rw [intervalIntegral.integral_sub (sum.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_add (plus.intervalIntegrable _ _) (minus.intervalIntegrable _ _),
      intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  change 2*π*B x ≤ ∫ θ in (0:ℝ)..2*π, B (x+W θ) at pos
  linarith only [pos,neg]

end Reduction
#print axioms Reduction.circles_of_laws
