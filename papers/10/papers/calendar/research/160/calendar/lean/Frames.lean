module

public import Principal
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# From paired orthonormal frames to independent principal coordinates

The inner products between the frames specify the variance of every linear
combination of their readings. Comparing the joint characteristic functions
allows coincident directions, without dividing by a principal sine.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d k : ℕ}

/-- The larger squared projection, computed from the two frames. -/
def readings (P Q : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (∑ i, ⟪P i, x⟫ ^ 2) (∑ i, ⟪Q i, x⟫ ^ 2)

/-- Record two coordinate vectors in a single Euclidean space. -/
def packCoords (f g : Fin k → ℝ) : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  WithLp.toLp 2 (Sum.elim f g)

private theorem pack_continuous {α : Type*} [TopologicalSpace α] {f g : α → Fin k → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => packCoords (f x) (g x)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin k ⊕ Fin k => ℝ)).comp' ?_
  refine continuous_pi ?_
  rintro (i | i)
  · exact (continuous_apply i).comp hf
  · exact (continuous_apply i).comp hg

private theorem pack_inner (f g : Fin k → ℝ) (t : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    ⟪packCoords f g, t⟫ = ∑ i, (t (.inl i) * f i + t (.inr i) * g i) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Finset.sum_add_distrib]
  simp [packCoords, mul_comm]

/-- Variance contributed by one pair with coefficients `u` and `v`. -/
private def quadratic (c u v : ℝ) : ℝ := u ^ 2 + v ^ 2 + 2 * c * u * v

/-- The squared norm of a linear combination splits by principal pairs. -/
private theorem frameNorm {P Q : Fin k → EuclideanSpace ℝ (Fin d)} {a : Fin k → ℝ}
    (hp : Orthonormal ℝ P) (hq : Orthonormal ℝ Q)
    (hpq : ∀ i j, ⟪P i, Q j⟫ = if i = j then a i else 0) (u v : Fin k → ℝ) :
    ‖∑ i, (u i • P i + v i • Q i)‖ ^ 2 = ∑ i, quadratic (a i) (u i) (v i) := by
  let R (i : Fin k) := u i • P i + v i • Q i
  have hqp (i j : Fin k) : ⟪Q i, P j⟫ = if j = i then a j else 0 :=
    (real_inner_comm (P j) (Q i)).trans (hpq j i)
  have h (i j : Fin k) :
      ⟪R i, R j⟫ = if i = j then quadratic (a i) (u i) (v i) else 0 := by
    simp only [R, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp hp, orthonormal_iff_ite.mp hq, hpq, hqp]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, quadratic]
      ring
    · simp [hij, Ne.symm hij]
  change ‖∑ i, R i‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp [inner_sum, h]

/-- Characteristic function of a single model pair at arbitrary real frequencies. -/
private theorem pairChar {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (u v : ℝ) :
    (∫ p, Complex.exp (↑(u * leftCoord c p + v * rightCoord c p) * Complex.I)
      ∂pairMeasure) = Complex.exp (-↑(quadratic c u v) / 2) := by
  let r := Real.sqrt (1 + c) * (u + v) / Real.sqrt 2
  let s := Real.sqrt (1 - c) * (u - v) / Real.sqrt 2
  have h (p : ℝ × ℝ) : u * leftCoord c p + v * rightCoord c p = r * p.1 + s * p.2 := by
    unfold leftCoord rightCoord r s
    ring
  have hsq : r ^ 2 + s ^ 2 = quadratic c u v := by
    unfold r s quadratic
    rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (add_nonneg zero_le_one hc.1), Real.sq_sqrt (sub_nonneg.mpr hc.2)]
    ring
  simp_rw [h, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [pairMeasure, integral_prod_mul (fun x : ℝ => Complex.exp (↑r * ↑x * Complex.I))
      (fun y : ℝ => Complex.exp (↑s * ↑y * Complex.I)), ← charFun_apply_real,
    ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add, ← hsq]
  simp only [Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_pow, NNReal.coe_one,
    Complex.ofReal_one]
  congr 1
  ring

/-- Read the two frames on a common Gaussian vector. -/
def frameCoords (P Q : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  packCoords (fun i => ⟪P i, x⟫) (fun i => ⟪Q i, x⟫)

/-- Read all model pairs, preserving the dependence within each pair. -/
def principalCoords (a : Fin k → ℝ) (x : Draw k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) :=
  packCoords (fun i => leftCoord (a i) (x i)) (fun i => rightCoord (a i) (x i))

theorem measurable_frameCoords (P Q : Fin k → EuclideanSpace ℝ (Fin d)) :
    Measurable (frameCoords P Q) := by
  apply Continuous.measurable
  unfold frameCoords
  apply pack_continuous <;> fun_prop

theorem measurable_principalCoords (a : Fin k → ℝ) : Measurable (principalCoords a) := by
  apply Continuous.measurable
  unfold principalCoords leftCoord rightCoord
  apply pack_continuous <;> fun_prop

private theorem frameChar {a : Fin k → ℝ} {P Q : Fin k → EuclideanSpace ℝ (Fin d)}
    (hp : Orthonormal ℝ P) (hq : Orthonormal ℝ Q)
    (hpq : ∀ i j, ⟪P i, Q j⟫ = if i = j then a i else 0)
    (t : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    charFun ((stdGaussian _).map (frameCoords P Q)) t =
      Complex.exp (-↑(∑ i, quadratic (a i) (t (.inl i)) (t (.inr i))) / 2) := by
  let w := ∑ i, (t (.inl i) • P i + t (.inr i) • Q i)
  have h (x : EuclideanSpace ℝ (Fin d)) : ⟪frameCoords P Q x, t⟫ = ⟪x, w⟫ := by
    rw [frameCoords, pack_inner, real_inner_comm w]
    simp only [w, sum_inner, inner_add_left, real_inner_smul_left]
  rw [charFun_apply, integral_map (measurable_frameCoords P Q).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [h]
  rw [← charFun_apply, charFun_stdGaussian, ← Complex.ofReal_pow]
  unfold w
  rw [frameNorm hp hq hpq]

private theorem principalChar {a : Fin k → ℝ} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (t : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    charFun ((source k).map (principalCoords a)) t =
      Complex.exp (-↑(∑ i, quadratic (a i) (t (.inl i)) (t (.inr i))) / 2) := by
  rw [charFun_apply, integral_map (measurable_principalCoords a).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [principalCoords, pack_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [source, integral_fintype_prod_eq_prod (E := fun _ : Fin k => ℝ × ℝ)
    (fun i p => Complex.exp (↑(t (.inl i) * leftCoord (a i) p +
      t (.inr i) * rightCoord (a i) p) * Complex.I))]
  simp_rw [fun i => pairChar (ha i) (t (.inl i)) (t (.inr i))]
  rw [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The full joint coordinate law from a Gaussian input agrees with the independent
pair model, even when some coordinates coincide. -/
theorem frame_joint {a : Fin k → ℝ} {P Q : Fin k → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hp : Orthonormal ℝ P) (hq : Orthonormal ℝ Q)
    (hpq : ∀ i j, ⟪P i, Q j⟫ = if i = j then a i else 0) :
    (stdGaussian _).map (frameCoords P Q) = (source k).map (principalCoords a) := by
  apply Measure.ext_of_charFun
  funext t
  exact (frameChar hp hq hpq t).trans (principalChar ha t).symm

/-- The larger squared projection has the principal-coordinate maximum law. -/
theorem frame_law {a : Fin k → ℝ} {P Q : Fin k → EuclideanSpace ℝ (Fin d)}
    (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) (hp : Orthonormal ℝ P) (hq : Orthonormal ℝ Q)
    (hpq : ∀ i j, ⟪P i, Q j⟫ = if i = j then a i else 0) :
    (stdGaussian _).map (readings P Q) = maximumLaw a := by
  let m (z : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :=
    max (∑ i, z (.inl i) ^ 2) (∑ i, z (.inr i) ^ 2)
  have hm : Measurable m := by unfold m; fun_prop
  have h := congrArg (Measure.map m) (frame_joint ha hp hq hpq)
  rw [Measure.map_map hm (measurable_frameCoords P Q),
    Measure.map_map hm (measurable_principalCoords a)] at h
  exact h

end CalendarLaw
