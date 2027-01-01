import Copies
import Weights
import Law
import DerivativeWave
import Whole

/-! Discharge the geometric and oscillatory hypotheses of Comparison.from_jets
for actual derivatives on Euclidean space, using the same weighted degree
within a row. The initial weights may be arbitrary positive reals. -/
open Set MeasureTheory Filter Real
open scoped ContDiff
noncomputable section
namespace Reduction.Jets
variable {ι J : Type*} [Fintype ι] {d : ℕ}
variable (l : ι → List (Fin (d+1))) (row : ι → J)

theorem law_eq (m : ℕ) : Grid.law (Fin m) = waveCube m := by
  unfold Grid.law Grid.cube waveCube
  exact Measure.restrict_congr_set
    (Measure.univ_pi_Ico_ae_eq_Icc.trans Measure.univ_pi_Ioo_ae_eq_Icc.symm)

def angle (i : ι) : ℝ := ((l i).length : ℝ) * π / 2

theorem test_cosine {χ : (Fin (d+1) → ℝ) → ℝ} (hχ : smoothTest χ)
    (w : Fin (d+1) → ℕ) (n : ℕ) (ξ : Fin (d+1) → ℝ) (δ : ℝ) :
    smoothTest (fun x => χ x * cos (phase w ξ n x + δ)) :=
  ⟨hχ.1.mul (smooth_cosine w ξ n δ),
    HasCompactSupport.mul_right (f':=fun x => cos (phase w ξ n x + δ)) hχ.2.1,
    (tsupport_mul_subset_left (g:=fun x => cos (phase w ξ n x + δ))).trans hχ.2.2⟩

variable [DecidableEq J]

theorem wave_residual (w : Fin (d+1) → ℕ) (hw : ∀ i, 0 < w i)
    (D : J → ℕ) (hD : ∀ i, deg w (l i) = D (row i))
    (r : J) (a : ℝ) (ξ : Fin (d+1) → ℝ) (δ : ℝ) :
    SmoothResidual (family l row)
      (fun n x => monomial (fun i => multi (l i)) row (angle l) r a ξ δ
        (cubePhase (fun k => (w k : ℝ)) ξ n x)) := by
  intro χ hχ comp sub _
  have cht : smoothTest χ := ⟨hχ,comp,sub⟩
  have est (i : ι) := derivative_wave w hw ξ δ (l i) χ hχ comp
  choose B hB err using est
  let C := |a| * ∑ i, B i
  refine ⟨C,1,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let f := fun x => χ x * cos (phase w ξ n x + δ)
  have tf : smoothTest f := test_cosine cht w n ξ δ
  let g := fun j x => if j = r then a * (((n:ℝ)^D j)⁻¹ * f x) else 0
  have tg (j : J) : smoothTest (g j) := by
    by_cases hj : j=r
    · simpa only [g,hj,ite_true] using test_mul (test_mul tf (((n:ℝ)^D r)⁻¹)) a
    simpa only [g,hj,ite_false] using! (test_zero (κ:=Fin (d+1)))
  have hg : array l row g ∈ family l row := ⟨g,tg,rfl⟩
  refine ⟨⟨_,hg⟩,continuous_family l row _ hg,?_⟩
  intro x
  rw [Real.rpow_one]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have nn : 0 ≤ C / n := div_nonneg
    (mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hB i)) hp.le
  apply (pi_norm_le_iff_of_nonneg nn).mpr
  intro i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,array,monomial]
  by_cases hi : row i = r
  · have fg : g (row i) = fun x => a * (((n:ℝ)^deg w (l i))⁻¹ * f x) := by
      simp [g,hi,hD]
    rw [fg,ite_eq_left hi,jet_const_mul _ a (test_mul tf _).1,jet_const_mul _ _ tf.1]
    have one := err i n hn x
    change |jet (l i) (fun y => ((n:ℝ)^deg w (l i))⁻¹ * f y) x -
      χ x * ((∏ j, ξ j ^ multi (l i) j) * cos (phase w ξ n x + δ + angle l i))| ≤ _ at one
    rw [jet_const_mul _ _ tf.1] at one
    have ph : cubePhase (fun k => (w k : ℝ)) ξ n x = phase w ξ n x := by
      simp [cubePhase,phase,Real.rpow_natCast]
    rw [ph]
    have bnd := (mul_le_mul_of_nonneg_left one (abs_nonneg a)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (Finset.single_le_sum (f:=B) (fun j _ => hB j) (Finset.mem_univ i)) hp.le) (abs_nonneg a))
    rw [← abs_mul, ← mul_div_assoc] at bnd
    refine le_trans (le_of_eq ?_) bnd
    congr 1
    ring
  · have fg : g (row i) = 0 := by ext; simp [g,hi]
    rw [fg,jet_zero,ite_eq_right hi,Pi.zero_apply,mul_zero,sub_zero,abs_zero]
    exact nn

/-- The weights are arbitrary positive reals and determine only which
orders may occur together. The proof uses an integer grid preserving
all equalities of degrees. -/
theorem jets (lam : Fin (d+1) → ℝ) (hlam : ∀ k, 0 < lam k)
    (pos : ∀ i, 0 < ∑ k, lam k * (multi (l i) k:ℝ))
    (levels : ∀ i j, row i = row j →
      (∑ k, lam k * (multi (l i) k:ℝ)) = ∑ k, lam k * (multi (l j) k:ℝ))
    (distinct : Function.Injective (fun i => (row i,multi (l i)))) :
    Comparison.JetTests (waveCube (d+1)) (family l row) (fun i => multi (l i)) row (angle l) := by
  classical
  obtain ⟨w,hw,keep⟩ := integer_weights lam hlam
  have same (i j) (eq : row i = row j) : deg w (l i) = deg w (l j) :=
    keep _ _ (levels i j eq)
  let D (j : J) := if h : ∃ i, row i = j then deg w (l h.choose) else 0
  have hd (i : ι) : deg w (l i) = D (row i) := by
    have h : ∃ k, row k = row i := ⟨i,rfl⟩
    rw [show D (row i) = deg w (l h.choose) from dite_eq_left h]
    exact same i _ h.choose_spec.symm
  have nz (i : ι) : ∃ k, 0 < multi (l i) k := by
    by_contra! z
    have none (k) : multi (l i) k = 0 := Nat.eq_zero_of_le_zero (z k)
    simpa [none] using pos i
  refine ⟨distinct,zero_family l row,?_,fun s _ => smul_family l row s,?_,?_⟩
  · intro u hu
    have compact := (continuous_family l row u hu).continuousOn.integrableOn_compact
      (μ:=volume) (isCompact_Icc (a:=(0 : Fin (d+1) → ℝ)) (b:=1))
    apply compact.mono_set
    intro x hx
    exact ⟨fun i => (mem_univ_pi.mp hx i).1.le,fun i => (mem_univ_pi.mp hx i).2.le⟩
  · intro K hk g
    rw [← law_eq]
    exact jet_boxes l row w hw D hd hk g
  intro K hk
  apply cube_wave_approximation (lam:=fun k => (w k:ℝ)) hk
    (fun k => by exact_mod_cast hw k) (zero_family l row) nz
  intro r a ξ δ _ _
  exact (wave_residual l row w hw D hd r a ξ δ).cutoffs

end Reduction.Jets
