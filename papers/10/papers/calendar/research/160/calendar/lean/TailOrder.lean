module

public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! The maximum-law transform is injective on the polynomials used here.
Only the auxiliary probability measure is relevant to this step. In particular
we never take a moment of a Cauchy variable. -/
@[expose] public section
noncomputable section
namespace CalendarLaw
open MeasureTheory Polynomial Filter

/-- The same auxiliary variable appears in every principal pair. -/
def argument (s v : ℝ) : ℝ := (1+v^2) * (s^2/(1+2*s))

def kernel (P : ℝ[X]) (s v : ℝ) : ℝ := 1 / Real.sqrt (P.eval (argument s v))

def mixture (μ : Measure ℝ) (P : ℝ[X]) (s : ℝ) : ℝ := ∫ v, kernel P s v ∂μ

variable {P Q : ℝ[X]} {s : ℝ} {μ : Measure ℝ}

/-- A single positive s suffices for all v, however heavy the tails. -/
theorem beyond (b : ℝ) : ∃ s : ℝ, 0 < s ∧ ∀ v, b ≤ argument s v := by
  let s := max 1 (3*b)
  have h : 1 ≤ s := le_max_left _ _
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one h
  refine ⟨s, hs, fun v => ?_⟩
  have h' : 3*b ≤ s := le_max_right _ _
  have hl : s / 3 ≤ s^2/(1+2*s) := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + 2*s)).2
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr h)]
  exact (show b ≤ s^2/(1+2*s) by linarith only [hl, h']).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg v)))

theorem tail_order (hne : P ≠ Q) :
    ∃ b : ℝ, (∀ x, b ≤ x → P.eval x < Q.eval x) ∨
      (∀ x, b ≤ x → Q.eval x < P.eval x) := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp (eventually_atTop_not_isRoot (sub_ne_zero.mpr hne))
  have roots (x : ℝ) (hx : b ≤ x) (y : ℝ) (hy : (P-Q).IsRoot y) : y < x := by
    by_contra! h
    exact hb y (hx.trans h) hy
  refine ⟨b, ?_⟩
  rcases le_total (P-Q).leadingCoeff 0 with h | h
  · left
    intro x hx
    have ht := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (roots x hx) h
    rwa [eval_sub, sub_neg] at ht
  · right
    intro x hx
    have ht := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (roots x hx) h
    rwa [eval_sub, sub_pos] at ht

theorem kernel_integrable [IsProbabilityMeasure μ]
    (hp : ∀ x : ℝ, 0 ≤ x → 1 ≤ P.eval x) (hs : 0 < s) :
    Integrable (kernel P s) μ := by
  have bound (v : ℝ) : 1 ≤ P.eval (argument s v) := hp _ (by unfold argument; positivity)
  have cont : Continuous (argument s) := by
    unfold argument
    exact (continuous_const.add (continuous_id'.pow 2)).mul continuous_const
  have pos (v : ℝ) : 0 < Real.sqrt (P.eval (argument s v)) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (bound v))
  have ck : Continuous (kernel P s) :=
    continuous_const.div (Real.continuous_sqrt.comp (P.continuous.comp cont))
      (fun v => (pos v).ne')
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' ck.aestronglyMeasurable
  apply ae_of_all
  intro v
  have lb : 1 ≤ Real.sqrt (P.eval (argument s v)) := by
    simpa using Real.sqrt_le_sqrt (bound v)
  rw [Real.norm_eq_abs, kernel, abs_of_pos (one_div_pos.mpr (pos v))]
  exact (div_le_iff₀ (pos v)).mpr (by rwa [one_mul])

theorem separated [IsProbabilityMeasure μ] (hs : 0 < s)
    (hp : ∀ x : ℝ, 0 ≤ x → 1 ≤ P.eval x)
    (hq : ∀ x : ℝ, 0 ≤ x → 1 ≤ Q.eval x)
    (ht : ∀ v, P.eval (argument s v) < Q.eval (argument s v)) :
    mixture μ P s ≠ mixture μ Q s := by
  have strict (v : ℝ) : kernel Q s v < kernel P s v := by
    have pos := lt_of_lt_of_le zero_lt_one (hp (argument s v) (by unfold argument; positivity))
    exact one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr pos) (Real.sqrt_lt_sqrt pos.le (ht v))
  intro he
  have same : kernel Q s =ᵐ[μ] kernel P s :=
    (integral_eq_iff_of_ae_le (kernel_integrable hq hs) (kernel_integrable hp hs)
      (ae_of_all μ (fun v => (strict v).le))).mp he.symm
  obtain ⟨v, hv⟩ := same.exists
  exact (strict v).ne hv

theorem polynomial_eq [IsProbabilityMeasure μ]
    (hp : ∀ x : ℝ, 0 ≤ x → 1 ≤ P.eval x)
    (hq : ∀ x : ℝ, 0 ≤ x → 1 ≤ Q.eval x)
    (he : ∀ s : ℝ, 0 < s → mixture μ P s = mixture μ Q s) :
    P = Q := by
  by_contra h
  obtain ⟨b, ho⟩ := tail_order h
  obtain ⟨s, hs, hb⟩ := beyond b
  rcases ho with ho | ho
  · exact separated hs hp hq (fun v => ho _ (hb v)) (he s hs)
  · exact separated hs hq hp (fun v => ho _ (hb v)) (he s hs).symm

end CalendarLaw
