import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! Transfer from a maximum of nonnegative products to a maximum of
angularly weighted vectors. The errors can be large at individual points.
Only their integrated maximum is required to be small. -/
open MeasureTheory NormedSpace Finset
noncomputable section
namespace Transfer
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- Only values of w on the unit sphere enter the nonzero terms.
def tested (w : H → ℝ) (b : ℝ) (z : H) : ℝ := ‖z‖ * w (normalize z) ^ b

theorem tested_zero (w : H → ℝ) (b : ℝ) : tested w b 0 = 0 := by
  simp [tested]

def cost (L a : ℝ) := 1+4*L/a

variable {v : H} {w : H → ℝ} {b L : ℝ}

theorem direction_error (hv : ‖v‖ = 1) {g : ℝ} (hg : 0 ≤ g) {z : H} (hz : z ≠ 0) :
    g * ‖normalize z - v‖ ≤ 2*‖z-g • v‖ := by
  have d := abs_norm_sub_norm_le (g • v) z
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,hv,mul_one,norm_sub_rev] at d
  have tri := dist_triangle (g • normalize z) z (g • v)
  simp only [dist_eq_norm] at tri
  have a : ‖g • normalize z - z‖ = |g - ‖z‖| := by
    rw [show g • normalize z - z = (g-‖z‖) • normalize z by
          rw [sub_smul,norm_smul_normalize],
        norm_smul,norm_normalize hz,mul_one,Real.norm_eq_abs]
  rw [a,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hg] at tri
  linarith only [tri,d]

theorem pointwise (hv : ‖v‖ = 1) (ha : 0 < w v) (hb : 0 < b) (hL : 0 ≤ L)
    (nn : ∀ x, ‖x‖ = 1 → 0 ≤ w x)
    (lip : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → |w x-w y| ≤ L*‖x-y‖)
    {g : ℝ} (hg : 0 ≤ g) (z : H) :
    (w v/2)^b*g ≤ tested w b z + ((w v/2)^b*cost L (w v))*‖z-g • v‖ := by
  have c : 0 < (w v/2)^b := Real.rpow_pos_of_pos (by positivity) _
  have big : 1 ≤ cost L (w v) := le_add_of_nonneg_right (by positivity)
  have en := norm_nonneg (z-g • v)
  have ed : ‖z-g • v‖ ≤ cost L (w v)*‖z-g • v‖ := le_mul_of_one_le_left en big
  rw [mul_assoc ((w v / 2)^b)]
  by_cases hz : z = 0
  · rw [hz,tested_zero,zero_add]
    apply mul_le_mul_of_nonneg_left _ c.le
    simpa [hz,norm_smul,hv,Real.norm_eq_abs,abs_of_nonneg hg] using ed
  have hn := norm_normalize hz
  by_cases good : w v/2 ≤ w (normalize z)
  · have m := abs_norm_sub_norm_le z (g • v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg,hv,mul_one] at m
    have up : g ≤ ‖z‖ + cost L (w v)*‖z-g • v‖ := by linarith only [ed,(abs_le.mp m).1]
    apply (mul_le_mul_of_nonneg_left up c.le).trans
    rw [mul_add,mul_comm _ ‖z‖]
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) good hb.le) (norm_nonneg _)) _
  have h := (abs_le.mp (lip (normalize z) v hn hv)).1
  have a : w v/2 ≤ L*‖normalize z-v‖ := by linarith only [h,good]
  have e := direction_error hv hg hz
  have low : g ≤ (4*L/w v)*‖z-g • v‖ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).mpr
    linarith only [mul_le_mul_of_nonneg_left a hg,mul_le_mul_of_nonneg_left e hL]
  have upper : g ≤ cost L (w v)*‖z-g • v‖ := by
    unfold cost; rw [add_mul,one_mul]
    exact low.trans (le_add_of_nonneg_left en)
  have pos : 0 ≤ tested w b z :=
    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (nn _ hn) _)
  exact (mul_le_mul_of_nonneg_left upper c.le).trans (le_add_of_nonneg_left pos)

variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

def peak (F : ι → Ω → ℝ) (x : Ω) := univ.sup' univ_nonempty (fun i => F i x)

def error (G : ι → Ω → ℝ) (Z : ι → Ω → H) (v : H) :=
  peak (fun i x => ‖Z i x - G i x • v‖)

def observed (Z : ι → Ω → H) (w : H → ℝ) (b : ℝ) :=
  peak (fun i x => tested w b (Z i x))

variable [MeasurableSpace Ω] {μ : Measure Ω} {G : ι → Ω → ℝ} {Z : ι → Ω → H}

-- The envelope may include additional scales, for example the entire dyadic supremum.
theorem integrated {F : Ω → ℝ} (hv : ‖v‖ = 1) (ha : 0 < w v) (hb : 0 < b) (hL : 0 ≤ L)
    (nn : ∀ x, ‖x‖ = 1 → 0 ≤ w x)
    (lip : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → |w x-w y| ≤ L*‖x-y‖)
    (hg : ∀ i x, 0 ≤ G i x) (dom : ∀ i x, tested w b (Z i x) ≤ F x)
    (ig : Integrable (peak G) μ) (ie : Integrable (error G Z v) μ) (iF : Integrable F μ) :
    (w v/2)^b * ((∫ x, peak G x ∂μ) - cost L (w v) * ∫ x, error G Z v x ∂μ)
      ≤ ∫ x, F x ∂μ := by
  let c := (w v/2)^b
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hd : 0 < cost L (w v) := by unfold cost; positivity
  have bound (x : Ω) : c*peak G x ≤ F x + (c*cost L (w v))*error G Z v x := by
    apply (le_div_iff₀' hc).mp
    apply sup'_le
    intro i hi
    apply (le_div_iff₀' hc).mpr
    have he : ‖Z i x - G i x • v‖ ≤ error G Z v x :=
      le_sup' (fun j => ‖Z j x - G j x • v‖) hi
    exact (pointwise hv ha hb hL nn lip (hg i x) (Z i x)).trans
      (add_le_add (dom i x) (mul_le_mul_of_nonneg_left he (mul_pos hc hd).le))
  have h := integral_mono (ig.const_mul c) (iF.add (ie.const_mul (c*cost L (w v)))) bound
  simp only [Pi.add_apply] at h
  rw [integral_add iF (ie.const_mul _),integral_const_mul,integral_const_mul] at h
  unfold c at h
  linarith only [h]

theorem maximum (hv : ‖v‖ = 1) (ha : 0 < w v) (hb : 0 < b) (hL : 0 ≤ L)
    (nn : ∀ x, ‖x‖ = 1 → 0 ≤ w x)
    (lip : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → |w x-w y| ≤ L*‖x-y‖)
    (hg : ∀ i x, 0 ≤ G i x)
    (ig : Integrable (peak G) μ) (ie : Integrable (error G Z v) μ)
    (it : Integrable (observed Z w b) μ) (n : ℕ)
    (mass : (n:ℝ)/47 ≤ ∫ x, peak G x ∂μ)
    (small : (∫ x, error G Z v x ∂μ) ≤ (n:ℝ)/(94*cost L (w v))) :
    (w v/2)^b * ((n:ℝ)/94) ≤ ∫ x, observed Z w b x ∂μ := by
  have dom (i : ι) (x : Ω) : tested w b (Z i x) ≤ observed Z w b x :=
    le_sup' (fun j => tested w b (Z j x)) (mem_univ i)
  apply le_trans _ (integrated hv ha hb hL nn lip hg dom ig ie it)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  have hd : 0 < 94*cost L (w v) := by unfold cost; positivity
  linarith only [mass,(le_div_iff₀ hd).mp small]

end Transfer
#print axioms Transfer.pointwise
#print axioms Transfer.integrated
#print axioms Transfer.maximum
