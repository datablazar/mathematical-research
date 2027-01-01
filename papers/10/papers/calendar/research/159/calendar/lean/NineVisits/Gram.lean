import NineVisits.Columns

/-! The Gram entries below are computed from the dates and the four integer cycles. -/

noncomputable section
namespace NineVisits
open Module
open scoped RealInnerProductSpace

/-- Nine times the centred Gram entry, computed in the integers. -/
def gram (t : Dates) (f g : ℕ → ℤ) : ℤ :=
  9 * (∑ i, f (t i) * g (t i)) - (∑ i, f (t i)) * ∑ i, g (t i)

theorem column_inner (t : Dates) (f g : ℕ → ℤ) :
    ⟪column t f, column t g⟫ = (gram t f g : ℝ) / 9 := by
  let x := samples t (fun n => f n)
  let y := samples t (fun n => g n)
  have h := Submodule.starProjection_inner_eq_zero x (center y : E) (center y).property
  rw [inner_sub_left, sub_eq_zero] at h
  rw [Submodule.coe_inner]
  change ⟪centered.starProjection x, (center y : E)⟫ = _
  rw [← h, PiLp.inner_apply]
  simp only [centering, Real.inner_apply, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, gram]
  push_cast
  simp only [x, y, samples, WithLp.ofLp_toLp]
  ring

theorem gram_C :
    ⟪column C c4, column C c4⟫ = 32/9 ∧
    ⟪column C c4, column C s4⟫ = -2/9 ∧
    ⟪column C s4, column C s4⟫ = 44/9 ∧
    ⟪column C c3, column C c3⟫ = 180/9 ∧
    ⟪column C c3, column C s3⟫ = -36/9 ∧
    ⟪column C s3, column C s3⟫ = 36/9 ∧
    ⟪column C c4, column C c3⟫ = 30/9 ∧
    ⟪column C c4, column C s3⟫ = -6/9 ∧
    ⟪column C s4, column C c3⟫ = -12/9 ∧
    ⟪column C s4, column C s3⟫ = -12/9 := by
  simp only [column_inner]
  norm_num [gram, Fin.sum_univ_succ, C, c4, s4, c3, s3]

theorem gram_D :
    ⟪column D c4, column D c4⟫ = 44/9 ∧
    ⟪column D c4, column D s4⟫ = -2/9 ∧
    ⟪column D s4, column D s4⟫ = 32/9 ∧
    ⟪column D c3, column D c3⟫ = 180/9 ∧
    ⟪column D c3, column D s3⟫ = 0 ∧
    ⟪column D s3, column D s3⟫ = 36/9 ∧
    ⟪column D c4, column D c3⟫ = 12/9 ∧
    ⟪column D c4, column D s3⟫ = -18/9 ∧
    ⟪column D s4, column D c3⟫ = -30/9 ∧
    ⟪column D s4, column D s3⟫ = 0 := by
  simp only [column_inner]
  norm_num [gram, Fin.sum_univ_succ, D, c4, s4, c3, s3]

private theorem pair_rank (a b : H)
    (h : ⟪a,b⟫ ^ 2 < ⟪a,a⟫ * ⟪b,b⟫) : finrank ℝ (pair a b) = 2 := by
  have hi : LinearIndependent ℝ ![a, b] := by
    apply linearIndependent_fin2.mpr
    change b ≠ 0 ∧ ∀ r : ℝ, r • b ≠ a
    constructor
    · intro hb
      simp [hb] at h
    · intro r hr
      have l : ⟪r • b, b⟫ = r * ⟪b, b⟫ := real_inner_smul_left b b r
      have s : ⟪r • b, r • b⟫ = r * ⟪r • b, b⟫ := real_inner_smul_right (r • b) b r
      rw [← hr, s, l] at h
      linarith
  exact (congrArg (fun u : Set H => finrank ℝ (Submodule.span ℝ u))
    (Matrix.range_cons_cons_empty a b ![]).symm).trans (finrank_span_eq_card hi)

theorem ranks :
    finrank ℝ (fit C (1/4)) = 2 ∧ finrank ℝ (fit C (1/3)) = 2 ∧
    finrank ℝ (fit D (1/4)) = 2 ∧ finrank ℝ (fit D (1/3)) = 2 := by
  obtain ⟨aa, ab, bb, cc, cd, dd, _⟩ := gram_C
  obtain ⟨ee, ef, ff, gg, gh, hh, _⟩ := gram_D
  have transfer {P Q : Submodule ℝ H} (h : P = Q) (hq : finrank ℝ Q = 2) : finrank ℝ P = 2 :=
    (congrArg (fun u : Submodule ℝ H => finrank ℝ u) h).trans hq
  refine ⟨transfer (fit_quarter C) (pair_rank _ _ ?_), transfer (fit_third C) (pair_rank _ _ ?_),
    transfer (fit_quarter D) (pair_rank _ _ ?_), transfer (fit_third D) (pair_rank _ _ ?_)⟩
  · rw [aa, ab, bb]; norm_num
  · rw [cc, cd, dd]; norm_num
  · rw [ee, ef, ff]; norm_num
  · rw [gg, gh, hh]; norm_num

end NineVisits
