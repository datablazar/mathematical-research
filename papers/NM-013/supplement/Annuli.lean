import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Summing the spatial annuli for the Fourier kernel of one localised symbol.
The two bounds for the squared L² mass are hypotheses. We split at the
unique dyadic interval containing A, where A is the reciprocal separation.
Each half is bounded by a geometric sum, even when d = 2 or 2m = d + 1.
-/

set_option warningAsError true

open Finset Real
namespace Annuli

variable {d m : ℕ} {A C R S b c : ℝ}

/-- Below the split, one power of the ratio S is available because d ≥ 2. -/
theorem inner (hd : 2 ≤ d) (hC : 0 ≤ C) (hR : 0 < R) (hS : 0 ≤ S)
    (hRA : R ≤ A) (hRS : R * S ≤ A) (hcs : c ^ 2 ≤ R ^ d * b)
    (hb : b * R ≤ C * A ^ 2) : c ^ 2 * S ≤ C * A ^ (d+1) := by
  have hA := hR.trans_le hRA
  apply le_of_mul_le_mul_right _ hR
  calc
    c ^ 2 * S * R = c ^ 2 * R * S := by ring
    _ ≤ R ^ d * (C * A ^ 2) * S := by
      apply mul_le_mul_of_nonneg_right _ hS
      refine (mul_le_mul_of_nonneg_right hcs hR.le).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C * R ^ (d-2) * (R * S) * A ^ 2 * R := by
      rw [show R ^ d = R ^ (d-2) * R ^ 2 by rw [← pow_add, Nat.sub_add_cancel hd]]
      ring
    _ ≤ C * A ^ (d-2) * A * A ^ 2 * R := by gcongr
    _ = C * A ^ (d+1) * R := by
      rw [show A ^ (d+1) = A ^ (d-2) * A ^ 3 by rw [← pow_add]; congr 1; omega]
      ring

/-- Above the split, the strict inequality d < 2m supplies one power of S. -/
theorem outer (hm : d < 2*m) (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 0 < R)
    (hS : 0 ≤ S) (hAR : A ≤ R) (hAS : A * S ≤ R)
    (hcs : c ^ 2 ≤ R ^ d * b) (hb : b * R ^ (2*m) ≤ C * A ^ (2*m+1)) :
    c ^ 2 * S ≤ C * A ^ (d+1) := by
  apply le_of_mul_le_mul_right _ (pow_pos hR (2*m))
  calc
    c ^ 2 * S * R ^ (2*m) = c ^ 2 * R ^ (2*m) * S := by ring
    _ ≤ R ^ d * (C * A ^ (2*m+1)) * S := by
      apply mul_le_mul_of_nonneg_right _ hS
      refine (mul_le_mul_of_nonneg_right hcs (by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = R ^ d * C * A ^ (d+1) * A ^ (2*m-d-1) * (A * S) := by
      rw [show A ^ (2*m+1) = A ^ (d+1) * A ^ (2*m-d-1) * A by
        rw [← pow_add, ← pow_succ]; congr 1; omega]
      ring
    _ ≤ R ^ d * C * A ^ (d+1) * R ^ (2*m-d-1) * R := by gcongr
    _ = C * A ^ (d+1) * R ^ (2*m) := by
      rw [show R ^ (2*m) = R ^ d * R ^ (2*m-d-1) * R by
        rw [← pow_add, ← pow_succ]; congr 1; omega]
      ring

private theorem geometric {X : ℝ} {k : ℕ} (hX : 0 ≤ X)
    (h : c ^ 2 * 2 ^ k ≤ X) : c ≤ (3/4 : ℝ) ^ k * √X := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) ^ k by positivity)
  refine h.trans ?_
  rw [mul_pow, sq_sqrt hX, pow_right_comm, mul_comm _ X, mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_right hX (one_le_pow₀ (by norm_num))

/-- The total L¹ cost is summable and its square costs at most 64 C A^(d+1).
Here c l is the L¹ cost and b l is the squared L² mass on the shell of
radius 2^l. The first shell can include the central box. Constants in the
volume bound may be absorbed by rescaling b and C together. -/
theorem shell_sum {b c : ℕ → ℝ} (hd : 2 ≤ d) (hm : d < 2*m)
    (hA : 1 ≤ A) (hC : 0 ≤ C) (hc : ∀ l, 0 ≤ c l)
    (hcs : ∀ l, c l ^ 2 ≤ ((2 : ℝ) ^ l) ^ d * b l)
    (hinner : ∀ l, (2 : ℝ) ^ l ≤ A → b l * 2 ^ l ≤ C * A ^ 2)
    (houter : ∀ l, A < (2 : ℝ) ^ l → b l * (2 ^ l) ^ (2*m) ≤ C * A ^ (2*m+1)) :
    Summable c ∧ (∑' l, c l) ^ 2 ≤ 64 * C * A ^ (d+1) := by
  obtain ⟨h, hlow, hhigh⟩ := exists_nat_pow_near hA (show (1 : ℝ) < 2 by norm_num)
  let X := C * A ^ (d+1)
  have hX : 0 ≤ X := by unfold X; positivity
  let f (k : ℕ) := (3/4 : ℝ) ^ k * √X
  have fs : Summable f :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have ft : ∑' k, f k = 4 * √X := by
    unfold f
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have first : ∑ l ∈ range (h+1), c l ≤ 4 * √X := by
    rw [← sum_range_reflect c, ← ft]
    refine le_trans (sum_le_sum ?_) (fs.sum_le_tsum (range (h+1)) (fun k _ => by
      unfold f; positivity))
    intro k hk
    rw [mem_range] at hk
    have hle : (2 : ℝ) ^ (h+1-1-k) ≤ A :=
      (pow_le_pow_right₀ (by norm_num) (by omega)).trans hlow
    exact geometric hX (inner hd hC (by positivity) (by positivity) hle
      (by rw [← pow_add, show h+1-1-k+k = h by omega]; exact hlow)
      (hcs _) (hinner _ hle))
  have last (k : ℕ) : c (k+(h+1)) ≤ f k := by
    have hlt : A < (2 : ℝ) ^ (k+(h+1)) :=
      hhigh.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact geometric hX (outer hm hC (by positivity) (by positivity) (by positivity) hlt.le
      (by rw [pow_add, mul_comm]; exact mul_le_mul_of_nonneg_left hhigh.le (by positivity))
      (hcs _) (houter _ hlt))
  have tail : Summable (fun k => c (k+(h+1))) :=
    Summable.of_nonneg_of_le (fun k => hc _) last fs
  have cs := (summable_nat_add_iff (f := c) (h+1)).mp tail
  refine ⟨cs, ?_⟩
  have total : ∑' l, c l ≤ 8 * √X := by
    rw [← cs.sum_add_tsum_nat_add (h+1)]
    have bound := (tail.tsum_le_tsum last fs).trans ft.le
    linarith only [first, bound]
  refine (pow_le_pow_left₀ (tsum_nonneg hc) total 2).trans_eq ?_
  rw [mul_pow, sq_sqrt hX]
  unfold X
  ring


open MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup E]
  {K : Ω → E}

private theorem shell_cauchy {s : Set Ω} (hs : μ s ≠ ⊤)
    (hK : MemLp K 2 (μ.restrict s)) :
    (∫ x in s, ‖K x‖ ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, ‖K x‖ ^ 2 ∂μ := by
  have := isFiniteMeasure_restrict.mpr hs
  have holder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (memLp_const (μ := μ.restrict s) (1 : ℝ))
    (show MemLp (fun x => ‖K x‖) (ENNReal.ofReal 2) (μ.restrict s) by
      rw [ENNReal.ofReal_ofNat]; exact hK.norm)
  simp only [norm_one, norm_norm, one_mul, Real.rpow_two, one_pow, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow] at holder
  refine (pow_le_pow_left₀ (integral_nonneg fun x => norm_nonneg _) holder 2).trans_eq ?_
  rw [mul_pow, sq_sqrt measureReal_nonneg, sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

/-- The kernel is integrable on the full measure space. It suffices to know
local L² membership, the shell volume and the two L² estimates on a measurable
partition. Neither global L¹ integrability nor a summation bound is assumed. -/
theorem kernel_bound {s : ℕ → Set Ω} {V : ℝ}
    (hd : 2 ≤ d) (hm : d < 2*m) (hA : 1 ≤ A) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hs : ∀ l, MeasurableSet (s l)) (hdisj : Pairwise (Function.onFun Disjoint s))
    (hcover : (⋃ l, s l) = Set.univ) (hfin : ∀ l, μ (s l) ≠ ⊤)
    (hvol : ∀ l, μ.real (s l) ≤ V * ((2 : ℝ) ^ l) ^ d)
    (hK : ∀ l, MemLp K 2 (μ.restrict (s l)))
    (hinner : ∀ l, (2 : ℝ) ^ l ≤ A →
      (∫ x in s l, ‖K x‖ ^ 2 ∂μ) * 2 ^ l ≤ C * A ^ 2)
    (houter : ∀ l, A < (2 : ℝ) ^ l →
      (∫ x in s l, ‖K x‖ ^ 2 ∂μ) * (2 ^ l) ^ (2*m) ≤ C * A ^ (2*m+1)) :
    Integrable K μ ∧ (∫ x, ‖K x‖ ∂μ) ^ 2 ≤ 64 * (V * C) * A ^ (d+1) := by
  let b (l : ℕ) := ∫ x in s l, ‖K x‖ ^ 2 ∂μ
  let c (l : ℕ) := ∫ x in s l, ‖K x‖ ∂μ
  have hcs (l : ℕ) : c l ^ 2 ≤ ((2 : ℝ) ^ l) ^ d * (V * b l) := by
    have hb : 0 ≤ b l := integral_nonneg fun x => sq_nonneg _
    refine (shell_cauchy (hfin l) (hK l)).trans ?_
    exact (mul_le_mul_of_nonneg_right (hvol l) hb).trans_eq (by ring)
  obtain ⟨summable, bound⟩ := shell_sum (b := fun l => V * b l) (c := c)
    hd hm hA (mul_nonneg hV hC) (fun l => integral_nonneg fun x => norm_nonneg _)
    hcs (fun l hl => by
      rw [mul_assoc, mul_assoc V C]
      exact mul_le_mul_of_nonneg_left (hinner l hl) hV)
    (fun l hl => by
      rw [mul_assoc, mul_assoc V C]
      exact mul_le_mul_of_nonneg_left (houter l hl) hV)
  have hlocal (l : ℕ) : IntegrableOn K (s l) μ := by
    have := isFiniteMeasure_restrict.mpr (hfin l)
    exact (hK l).integrable (by norm_num)
  have hi := integrableOn_iUnion_of_summable_integral_norm hlocal summable
  have ht := integral_iUnion hs hdisj hi.norm
  rw [hcover, integrableOn_univ] at hi
  rw [hcover, setIntegral_univ] at ht
  exact ⟨hi, by rw [ht]; exact bound⟩

end Annuli
#print axioms Annuli.inner
#print axioms Annuli.outer
#print axioms Annuli.shell_sum
#print axioms Annuli.kernel_bound
