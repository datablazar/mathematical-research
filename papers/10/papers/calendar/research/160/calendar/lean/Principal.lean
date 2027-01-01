module

public import PairLaw
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# The two energies in principal coordinates

Each pair of energies uses the same two independent standard normal inputs.
At cosine one the second input is simply unused. This realisation does not
assume that the two subspaces have trivial intersection.
-/

@[expose] public section
noncomputable section
namespace CalendarLaw
open MeasureTheory ProbabilityTheory

abbrev Draw (k : ℕ) := Fin k → ℝ × ℝ
def source (k : ℕ) : Measure (Draw k) := Measure.pi fun _ => pairMeasure

instance sourceProb (k : ℕ) : IsProbabilityMeasure (source k) := by
  unfold source
  infer_instance

def leftCoord (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1+c)*p.1 + Real.sqrt (1-c)*p.2) / Real.sqrt 2

def rightCoord (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (1+c)*p.1 - Real.sqrt (1-c)*p.2) / Real.sqrt 2

variable {k : ℕ}

def larger (a : Fin k → ℝ) (x : Draw k) : ℝ :=
  max (∑ i, leftCoord (a i) (x i) ^ 2) (∑ i, rightCoord (a i) (x i) ^ 2)

def maximumLaw (a : Fin k → ℝ) : Measure ℝ := (source k).map (larger a)

def midpoint (a : Fin k → ℝ) (x : Draw k) : ℝ := ∑ i, centre (a i) (x i)
def displacement (a : Fin k → ℝ) (x : Draw k) : ℝ := ∑ i, offset (a i) (x i)

theorem measurable_larger (a : Fin k → ℝ) : Measurable (larger a) := by
  have hc : Continuous (larger a) := by
    unfold larger leftCoord rightCoord
    fun_prop
  exact hc.measurable

theorem sum_difference {c : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1) (p : ℝ × ℝ) :
    leftCoord c p ^ 2 = centre c p + offset c p ∧
    rightCoord c p ^ 2 = centre c p - offset c p := by
  have h : 0 ≤ 1+c := add_nonneg zero_le_one hc.1
  have h' : 0 ≤ 1-c := sub_nonneg.mpr hc.2
  have aux : Real.sqrt (1-c^2) = Real.sqrt (1+c)*Real.sqrt (1-c) := by
    rw [show 1-c^2 = (1+c)*(1-c) by ring, Real.sqrt_mul h]
  unfold leftCoord rightCoord centre offset
  rw [aux, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    add_sq, sub_sq, mul_pow, mul_pow, Real.sq_sqrt h, Real.sq_sqrt h']
  constructor <;> ring

theorem larger_eq {a : Fin k → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (x : Draw k) :
    larger a x = midpoint a x + |displacement a x| := by
  unfold larger
  simp_rw [(fun i => (sum_difference (ha i) (x i)).1),
    (fun i => (sum_difference (ha i) (x i)).2), Finset.sum_add_distrib, Finset.sum_sub_distrib]
  change max (midpoint a x + displacement a x) (midpoint a x - displacement a x) = _
  rcases le_total 0 (displacement a x) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith)]
  · rw [abs_of_nonpos h, max_eq_right (by linarith), sub_eq_add_neg]

def wave (a : Fin k → ℝ) (s : ℝ) (x : Draw k) (v : ℝ) : ℂ :=
  Complex.exp (↑(-s * midpoint a x) + Complex.I * (v : ℂ) * ↑(s * displacement a x))

theorem wave_integrable {a : Fin k → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : 0 < s) :
    Integrable (Function.uncurry (wave a s)) ((source k).prod (cauchyMeasure 0 1)) := by
  have hc : Continuous (Function.uncurry (wave a s)) := by
    unfold Function.uncurry wave midpoint displacement centre offset
    fun_prop
  apply (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable
  apply ae_of_all
  rintro ⟨x, v⟩
  have hz : 0 ≤ midpoint a x := Finset.sum_nonneg fun i _ => centre_nonneg (ha i) (x i)
  simp only [Function.uncurry_apply_pair, wave, Complex.norm_exp, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) hz

theorem wave_product (a : Fin k → ℝ) (s : ℝ) (x : Draw k) (v : ℝ) :
    wave a s x v = ∏ i, Complex.exp (↑(-s * centre (a i) (x i)) +
      Complex.I * (v : ℂ) * ↑(s * offset (a i) (x i))) := by
  simp only [wave, midpoint, displacement, Finset.mul_sum, Complex.ofReal_sum,
    ← Finset.sum_add_distrib, Complex.exp_sum]

/-- The Fourier mixture for a common auxiliary variable. -/
theorem mixture_identity
    (char : ∀ u : ℝ, (∫ v : ℝ, Complex.exp (Complex.I * (v : ℂ) * (u : ℂ))
      ∂cauchyMeasure 0 1) = (Real.exp (-|u|) : ℂ))
    {a : Fin k → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) {s : ℝ} (hs : 0 < s) :
    (↑(∫ z, Real.exp (-s*z) ∂maximumLaw a) : ℂ) =
      ∫ v : ℝ, ∫ x, wave a s x v ∂source k ∂cauchyMeasure 0 1 := by
  have hfun : Continuous (fun z : ℝ => Real.exp (-s*z)) := by fun_prop
  unfold maximumLaw
  rw [integral_map (measurable_larger a).aemeasurable hfun.aestronglyMeasurable,
    ← integral_complex_ofReal, ← integral_integral_swap (wave_integrable ha hs)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [wave, Complex.exp_add]
  rw [integral_const_mul, char, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    ← Real.exp_add, larger_eq ha, abs_mul, abs_of_pos hs]
  congr 2
  ring

end CalendarLaw
