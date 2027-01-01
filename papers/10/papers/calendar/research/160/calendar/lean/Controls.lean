module
public import Joint
public import Endpoints
import Mathlib.Tactic.FinCases

/-!
# Small exact controls

Two planes in three dimensions have a forced common direction. A
permutation of only the second frame can break the diagonal identity.
The last control rejects a changed sign in the Gaussian determinant.
-/
@[expose] public section
noncomputable section
namespace CalendarLaw.Tests
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

def basis3 (i : Fin 3) := (EuclideanSpace.basisFun (Fin 3) ℝ) i
def first (i : Fin 2) := basis3 (if i = 0 then 0 else 1)
def second (i : Fin 2) := basis3 (if i = 0 then 0 else 2)
def angles (i : Fin 2) : ℝ := if i = 0 then 1 else 0

private theorem basisGram (i j : Fin 3) : ⟪basis3 i, basis3 j⟫ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j

theorem overlap : (stdGaussian _).map (readings first second) = maximumLaw angles := by
  apply frame_law
  · intro i
    fin_cases i <;> norm_num [angles]
  · apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [first, basisGram] <;> norm_num
  · apply orthonormal_iff_ite.mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [second, basisGram] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [first, second, angles, basisGram] <;> norm_num

theorem coincide {d k : ℕ} (P : Fin k → EuclideanSpace ℝ (Fin d)) (hp : Orthonormal ℝ P) :
    (stdGaussian _).map (readings P P) = maximumLaw (fun _ : Fin k => 1) :=
  frame_law (fun _ => by simp) hp hp (orthonormal_iff_ite.mp hp)

theorem rank_zero {d : ℕ} (P Q : Fin 0 → EuclideanSpace ℝ (Fin d)) (a : Fin 0 → ℝ) :
    (stdGaussian _).map (readings P Q) = maximumLaw a := by
  apply frame_law (fun i => Fin.elim0 i)
  · exact orthonormal_iff_ite.mpr fun i => Fin.elim0 i
  · exact orthonormal_iff_ite.mpr fun i => Fin.elim0 i
  · exact fun i => Fin.elim0 i

theorem mismatched_indices : ¬ ∃ a : Fin 2 → ℝ, ∀ i j,
    ⟪first i, second (1 - j)⟫ = if i = j then a i else 0 := by
  rintro ⟨a, h⟩
  specialize h 0 1
  simp only [first, second, basisGram] at h
  norm_num at h

theorem unit_pair {s : ℝ} (hs : 0 < s) (v : ℝ) :
    (∫ p, Complex.exp (↑(-s * centre 1 p) + Complex.I * (v : ℂ) * ↑(s * offset 1 p))
      ∂pairMeasure) = ↑(1 / Real.sqrt (1 + 2 * s) : ℝ) := by
  simpa using pair_factor (c := 1) (by simp) hs v

theorem orthogonal_pair {s : ℝ} (hs : 0 < s) :
    (∫ p, Complex.exp (↑(-s * centre 0 p) : ℂ) ∂pairMeasure) = ↑(1 / (1 + s) : ℝ) := by
  have h : 1 + 2 * s + s ^ 2 = (1 + s) ^ 2 := by ring
  simpa [h, Real.sqrt_sq (show 0 ≤ 1 + s by positivity)] using
    pair_factor (c := 0) (by simp) hs 0

theorem wrong_sign :
    (∫ p, Complex.exp (↑(-(1 : ℝ) * centre 0 p) + Complex.I * ↑(1 : ℝ) * ↑((1 : ℝ) * offset 0 p))
      ∂pairMeasure) ≠ ↑(1 / Real.sqrt 3 : ℝ) := by
  rw [pair_factor (by simp) (by norm_num)]
  rw [Ne, Complex.ofReal_inj, one_div, one_div, inv_inj, Real.sqrt_inj (by norm_num) (by norm_num)]
  norm_num

end CalendarLaw.Tests
