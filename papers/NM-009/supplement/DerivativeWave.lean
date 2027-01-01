import Jets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Directional derivatives of a cutoff cosine under anisotropic scaling.
A derivative on the oscillation changes the phase by π/2. A derivative
on the cutoff leaves at least one inverse power of n after scaling. -/

open scoped ContDiff
noncomputable section
namespace Reduction.Jets

variable {κ : Type*} [Fintype κ]

def phase (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (x : κ → ℝ) : ℝ :=
  ∑ i, (n : ℝ) ^ w i * ξ i * x i

private def phaseL (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) : (κ → ℝ) →L[ℝ] ℝ where
  toFun := phase w ξ n
  map_add' := by intro x y; simp [phase, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    simp only [phase, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  cont := by unfold phase; fun_prop

theorem smooth_cosine (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (δ : ℝ) :
    ContDiff ℝ ∞ (fun x => Real.cos (phase w ξ n x + δ)) :=
  ((phaseL w ξ n).contDiff.add contDiff_const).cos

private def wave (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (δ : ℝ)
    (χ : (κ → ℝ) → ℝ) (x : κ → ℝ) :=
  χ x * Real.cos (phase w ξ n x + δ)

private lemma smooth_wave (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (δ : ℝ)
    {χ : (κ → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (wave w ξ n δ χ) :=
  hχ.mul (smooth_cosine w ξ n δ)

variable [DecidableEq κ]

private lemma phase_single (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (i : κ) :
    phase w ξ n (Pi.single i 1) = (n : ℝ) ^ w i * ξ i := by
  simp [phase, Pi.single_apply, mul_ite]

private lemma part_wave (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (δ : ℝ)
    {χ : (κ → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : κ) :
    part i (wave w ξ n δ χ) =
      fun x => wave w ξ n δ (part i χ) x +
        ((n : ℝ) ^ w i * ξ i) * wave w ξ n (δ + Real.pi/2) χ x := by
  funext x
  have d := (((phaseL w ξ n).hasFDerivAt (x := x)).add_const δ).cos
  have e := ((hχ.differentiable (by simp) x).hasFDerivAt.mul d).fderiv
  unfold part
  change fderiv ℝ (χ * fun y => Real.cos (phaseL w ξ n y + δ)) x (Pi.single i 1) = _
  rw [e]
  change χ x * (-Real.sin (phase w ξ n x + δ) * phase w ξ n (Pi.single i 1)) +
    Real.cos (phase w ξ n x + δ) * part i χ x =
    part i χ x * Real.cos (phase w ξ n x + δ) +
    ((n : ℝ) ^ w i * ξ i) * (χ x * Real.cos (phase w ξ n x + (δ + Real.pi/2)))
  rw [phase_single, ← add_assoc (phase w ξ n x) δ, Real.cos_add_pi_div_two]
  ring

private lemma jet_wave (w : κ → ℕ) (ξ : κ → ℝ) (n : ℕ) (δ : ℝ)
    {χ : (κ → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (i : κ) (l : List κ) :
    jet (i::l) (wave w ξ n δ χ) = fun x =>
      jet l (wave w ξ n δ (part i χ)) x +
        ((n : ℝ) ^ w i * ξ i) * jet l (wave w ξ n (δ + Real.pi/2) χ) x := by
  have main := smooth_wave w ξ n (δ + Real.pi/2) hχ
  have other := smooth_wave w ξ n δ (smooth_part i hχ)
  rw [jet, part_wave w ξ n δ hχ,
    jet_add l other (contDiff_const.mul main), jet_const_mul l _ main]

private lemma prod_cons (ξ : κ → ℝ) (i : κ) (l : List κ) :
    (∏ j, ξ j ^ multi (i::l) j) = ξ i * ∏ j, ξ j ^ multi l j := by
  simp only [multi, List.count_cons, pow_add, Finset.prod_mul_distrib]
  simp [apply_ite, mul_comm]

private lemma sum_error {a b c t r q N K B : ℝ} (hN : 1 ≤ N) (hr : N ≤ r)
    (hK : 0 ≤ K) (ha : |q⁻¹ * a| ≤ K) (hb : |q⁻¹ * b - c| ≤ B/N) :
    |(r*q)⁻¹ * (a + r*t*b) - t*c| ≤ (K + |t| * B)/N := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have rp : 0 < r := hn.trans_le hr
  have e : (r*q)⁻¹ * (a + r*t*b) - t*c =
      (q⁻¹*a)/r + t*(q⁻¹*b-c) := by
    rw [mul_inv_rev]
    field_simp
    ring
  rw [e, add_div, mul_div_assoc |t| B N]
  apply le_trans (abs_add_le _ _)
  rw [abs_div, abs_of_pos rp, abs_mul t]
  exact add_le_add ((div_le_div_of_nonneg_right ha rp.le).trans
    (div_le_div_of_nonneg_left hK hn hr)) (mul_le_mul_of_nonneg_left hb (abs_nonneg t))

private lemma free_bound {a b u d N B C : ℝ} (hN : 1 ≤ N) (hB : 0 ≤ B)
    (hd : |d| ≤ C) (ha : |a - d * (b * Real.cos u)| ≤ B/N) :
    |a| ≤ B + C * |b| := by
  have h1 : |a - d * (b * Real.cos u)| ≤ B :=
    ha.trans (div_le_self hB hN)
  have h2 : |d * (b * Real.cos u)| ≤ C * |b| := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hd (mul_le_of_le_one_right (abs_nonneg b) (Real.abs_cos_le_one u))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hd)
  have h := abs_add_le (a - d * (b * Real.cos u)) (d * (b * Real.cos u))
  rw [sub_add_cancel] at h
  exact h.trans (add_le_add h1 h2)

private lemma normalized_estimate (w : κ → ℕ) (hw : ∀ i, 0 < w i) (ξ : κ → ℝ)
    (l : List κ) (χ : (κ → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (n : ℕ), 1 ≤ n → ∀ x,
      |((n : ℝ) ^ deg w l)⁻¹ * jet l (wave w ξ n δ χ) x -
       χ x * ((∏ j, ξ j ^ multi l j) *
         Real.cos (phase w ξ n x + δ + (l.length : ℝ)*Real.pi/2))| ≤ B/(n : ℝ) := by
  induction l generalizing χ with
  | nil =>
    refine ⟨0, le_rfl, ?_⟩
    intro δ n _ x
    simp [deg, jet, wave, multi]
  | cons i l ih =>
    have hd := smooth_part i hχ
    have hdc := compact_part i hc
    obtain ⟨B, hB, main⟩ := ih χ hχ hc
    obtain ⟨D, hD, other⟩ := ih (part i χ) hd hdc
    obtain ⟨C, hC⟩ := hdc.exists_bound_of_continuous hd.continuous
    have cp := (norm_nonneg _).trans (hC 0)
    let K := D + C * |∏ j, ξ j ^ multi l j|
    have hK : 0 ≤ K := add_nonneg hD (mul_nonneg cp (abs_nonneg _))
    refine ⟨K + |ξ i| * B, add_nonneg hK (mul_nonneg (abs_nonneg _) hB), ?_⟩
    intro δ n hn x
    have hN : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hr : (n : ℝ) ≤ (n : ℝ) ^ w i := by
      simpa using pow_le_pow_right₀ hN (show 1 ≤ w i from hw i)
    have hx := hC x
    rw [Real.norm_eq_abs] at hx
    have cutoff := free_bound hN hD hx (other δ n hn x)
    have combined := sum_error (t := ξ i) hN hr hK cutoff (main (δ + Real.pi/2) n hn x)
    have angle : phase w ξ n x + δ + ((i::l).length : ℝ)*Real.pi/2 =
        phase w ξ n x + (δ + Real.pi/2) + (l.length : ℝ)*Real.pi/2 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
    rw [deg_cons, pow_add, jet_wave w ξ n δ hχ, prod_cons, angle]
    rw [mul_assoc (ξ i), mul_left_comm (χ x) (ξ i)]
    exact combined

/-- One global error constant for all offsets, all positive integer
scales, and all spatial points. No lower bound on any |ξ i| is used. -/
theorem derivative_wave_uniform (w : κ → ℕ) (hw : ∀ i, 0 < w i) (ξ : κ → ℝ)
    (l : List κ) (χ : (κ → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (δ : ℝ) (n : ℕ), 1 ≤ n → ∀ x,
      |jet l (fun y => ((n : ℝ) ^ deg w l)⁻¹ *
        (χ y * Real.cos (phase w ξ n y + δ))) x -
       χ x * ((∏ j, ξ j ^ multi l j) *
         Real.cos (phase w ξ n x + δ + (l.length : ℝ)*Real.pi/2))| ≤ B/(n : ℝ) := by
  obtain ⟨B, hB, bound⟩ := normalized_estimate w hw ξ l χ hχ hc
  refine ⟨B, hB, ?_⟩
  intro δ n hn x
  rw [jet_const_mul l _ (hχ.mul (smooth_cosine w ξ n δ))]
  exact bound δ n hn x

theorem derivative_wave (w : κ → ℕ) (hw : ∀ i, 0 < w i) (ξ : κ → ℝ) (δ : ℝ)
    (l : List κ) (χ : (κ → ℝ) → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x,
      |jet l (fun y => ((n : ℝ) ^ deg w l)⁻¹ *
        (χ y * Real.cos (phase w ξ n y + δ))) x -
       χ x * ((∏ j, ξ j ^ multi l j) *
         Real.cos (phase w ξ n x + δ + (l.length : ℝ)*Real.pi/2))| ≤ B/(n : ℝ) := by
  obtain ⟨B, hB, bound⟩ := derivative_wave_uniform w hw ξ l χ hχ hc
  exact ⟨B, hB, bound δ⟩

end Reduction.Jets
#print axioms Reduction.Jets.smooth_cosine
#print axioms Reduction.Jets.derivative_wave_uniform
#print axioms Reduction.Jets.derivative_wave
