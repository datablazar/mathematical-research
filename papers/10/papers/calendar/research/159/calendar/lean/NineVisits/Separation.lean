import NineVisits.Geometry

/-! A sum of squares for C, and two small fitted values for D. -/

noncomputable section
namespace NineVisits
open scoped RealInnerProductSpace

/-- The integer certificate bounds every pair of vectors in the two fitted planes. -/
theorem bound_C (p : H) (hp : p ∈ quarter C) (q : H) (hq : q ∈ third C) :
    50 * ⟪p,q⟫ ≤ 12 * (‖p‖^2 + ‖q‖^2) := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp hp
  obtain ⟨z, w, rfl⟩ := Submodule.mem_span_pair.mp hq
  obtain ⟨aa, ab, bb, cc, cd, dd, ac, ad, bc, bd⟩ := gram_C
  have hp := combination_sq (column C c4) (column C s4) x y
  have hq := combination_sq (column C c3) (column C s3) z w
  have hx := combination_inner (column C c4) (column C s4) (column C c3) (column C s3) x y z w
  rw [aa, ab, bb] at hp
  rw [cc, cd, dd] at hq
  rw [ac, ad, bc, bd] at hx
  rw [hp, hq, hx]
  have hs : 0 ≤ (72*w - 72*z + 25*x + 50*y)^2 + 4*(72*z - 25*x + 25*y)^2 +
      962*(x+y)^2 + 521*x^2 + 374*y^2 := by positivity
  linarith only [hs]

theorem disjoint_C : Disjoint (hit (fit C (1/4))) (hit (fit C (1/3))) := by
  rw [fit_quarter, fit_third]
  exact no_joint _ _ bound_C

theorem impossible_C (u : H) :
    ¬ (37/50 < power (fit C (1/4)) u ∧ 37/50 < power (fit C (1/3)) u) :=
  fun h => Set.disjoint_left.mp disjoint_C h.1 h.2

/-- A direction in the mean-zero space. Its norm squared is exactly 956/9. -/
def pD := (2 : ℝ) • column D c4 + (-2 : ℝ) • column D s4
def qD := (1 : ℝ) • column D c3 + (-2 : ℝ) • column D s3
def witness : H := pD + qD

theorem joint_D : ‖witness‖^2 = 956/9 ∧ witness ∈ hit (fit D (1/4)) ∩ hit (fit D (1/3)) := by
  rw [fit_quarter, fit_third]
  obtain ⟨aa, ab, bb, cc, cd, dd, ac, ad, bc, bd⟩ := gram_D
  refine joint_test _ _ pD qD (Submodule.mem_span_pair.mpr ⟨2, -2, rfl⟩)
    (Submodule.mem_span_pair.mpr ⟨1, -2, rfl⟩) ?_ ?_ ?_
  · have hp := combination_sq (column D c4) (column D s4) 2 (-2)
    rw [aa, ab, bb] at hp
    exact hp.trans (by norm_num)
  · have hq := combination_sq (column D c3) (column D s3) 1 (-2)
    rw [cc, cd, dd] at hq
    exact hq.trans (by norm_num)
  · have hx := combination_inner (column D c4) (column D s4) (column D c3) (column D s3)
      2 (-2) 1 (-2)
    rw [ac, ad, bc, bd] at hx
    exact hx.trans (by norm_num)

theorem possible_D :
    0 < ‖witness‖^2 ∧ 37/50 < power (fit D (1/4)) witness ∧
      37/50 < power (fit D (1/3)) witness :=
  ⟨by rw [joint_D.1]; norm_num, joint_D.2⟩

end NineVisits
