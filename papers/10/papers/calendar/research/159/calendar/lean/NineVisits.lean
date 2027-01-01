import NineVisits.LeastSquares

/-!
A counterexample at one fixed threshold. The quantities in the final
comparison use the unrestricted real least-squares coefficients.
-/

noncomputable section
namespace NineVisits
open Module
open scoped NNReal

theorem calendar_counterexample (m : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    StrictMono C ∧ StrictMono D ∧
    adjacent C ≠ adjacent D ∧ adjacent C ≠ (adjacent D).reverse ∧
    (adjacent C).Perm (adjacent D) ∧
    (distances C).Perm (distances D) ∧ (distances C).length = 36 ∧
    (∀ f : ℝ, window C f = window D f) ∧
    finrank ℝ (fit C (1/4)) = 2 ∧ finrank ℝ (fit C (1/3)) = 2 ∧
    finrank ℝ (fit D (1/4)) = 2 ∧ finrank ℝ (fit D (1/3)) = 2 ∧
    leastSquaresAlarm D m v < leastSquaresAlarm C m v := by
  obtain ⟨h1, h2, h3, h4⟩ := ranks
  exact ⟨increasing.1, increasing.2, gap_counts.2.2.1, gap_counts.2.2.2,
    same_adjacent, same_distances.1, same_distances.2, same_window,
    h1, h2, h3, h4, strict_leastSquares m v hv⟩

end NineVisits
