import SupportBase

/-! The perfect positive fit in the common-rectangle support lemma. -/
noncomputable section
namespace PearsonSupport
open PearsonFace

variable {T : Type} [Fintype T] [DecidableEq T] {D E : Intervals T}
  {A : Finset T} {x y : T → ℝ}

/-- Equality in the correlation bound makes the regression residual constant. -/
private theorem line_of_unit (hx : D.Allows x) (hy : E.Allows y)
    (hr : pearson x y = 1) (i : T) :
    ∃ m b : ℝ, 0 < m ∧ ∀ j, y j = m * x j + b := by
  have hpq := mul_pos hx.scatter hy.scatter
  rw [pearson, ratio, div_eq_iff (Real.sqrt_pos.mpr hpq).ne', one_mul] at hr
  let m := bil (K T) x y / bil (K T) x x
  have hm : 0 < m := div_pos (hr.symm ▸ Real.sqrt_pos.mpr hpq) hx.scatter
  have hmp : m * bil (K T) x x = bil (K T) x y := div_mul_cancel₀ _ hx.scatter.ne'
  have hmf : m * bil (K T) x y = bil (K T) y y := by
    unfold m
    rw [div_mul_eq_mul_div, ← sq, hr, Real.sq_sqrt hpq.le, mul_div_cancel_left₀ _ hx.scatter.ne']
  have hz : bil (K T) (y + (-m) • x) (y + (-m) • x) = 0 := by
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
      K_symm y x, neg_mul, hmp, hmf]
    ring
  refine ⟨m, y i - m * x i, hm, fun j => ?_⟩
  have h := K_zero hz j i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  linarith only [h]

private theorem unit_of_line (hx : D.Allows x) {m b : ℝ} (hm : 0 < m)
    (h : ∀ j, y j = m * x j + b) : pearson x y = 1 := by
  have e : y = m • x + b • (1 : T → ℝ) := by
    funext j
    simp [h]
  calc
    pearson x y = pearson x (m • x) := by
      rw [e, pearson, pearson, K_symm x (_ + _), K_shift, K_shift,
        K_symm (m • x) (_ + _), K_shift, K_symm (m • x) x]
    _ = pearson x x := by simpa only [one_smul] using pearson_smul x x zero_lt_one hm
    _ = 1 := by rw [pearson, ratio, Real.sqrt_mul_self hx.scatter.le, div_self hx.scatter.ne']

/-- Moving down the line from a feasible point meets the left or lower side.
The coordinatewise upper bounds are preserved, even for a degenerate box. -/
private theorem first_point {m b l d s : ℝ} (hm : 0 < m) (hl : l ≤ s) (hd : d ≤ m * s + b) :
    ∃ a, (l ≤ a ∧ a ≤ s) ∧ (d ≤ m * a + b ∧ m * a + b ≤ m * s + b) ∧
      (a = l ∨ m * a + b = d) := by
  let a := max l ((d - b) / m)
  have ha : a ≤ s := max_le hl ((div_le_iff₀' hm).mpr (sub_le_iff_le_add.mpr hd))
  refine ⟨a, ⟨le_max_left .., ha⟩, ⟨?_, add_le_add_left (mul_le_mul_of_nonneg_left ha hm.le) _⟩,
    ?_⟩
  · exact sub_le_iff_le_add.mp ((div_le_iff₀' hm).mp (le_max_right ..))
  · rcases max_choice l ((d - b) / m) with h | h
    · exact .inl h
    · right
      rw [show a = (d - b) / m from h, mul_div_cancel₀ _ hm.ne', sub_add_cancel]

omit [Fintype T] in
private theorem repeat_allowed (hd : Shared D A) (hx : D.Allows x)
    {i : T} (hi : i ∈ A) {a : ℝ} (ha : (D.lo i : ℝ) ≤ a ∧ a ≤ x i) :
    D.Allows (fun j => if j ∈ A then a else x j) := by
  intro j
  by_cases hj : j ∈ A
  · obtain ⟨lo, hi'⟩ := hd j hj i hi
    simp only [ite_eq_left hj, lo, hi']
    exact ⟨ha.1, ha.2.trans (hx i).2⟩
  · simpa only [ite_eq_right hj] using hx j

/-- A feasible perfect fit can use just one repeated boundary point on A. -/
theorem unit_support (hd : Shared D A) (he : Shared E A) (hx : D.Allows x) (hy : E.Allows y)
    (hr : pearson x y = 1) :
    ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = 1 ∧ One A u v ∧ Boundary D E A u v := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨x, y, hx, hy, hr, by simp [One], by simp [Boundary]⟩
  obtain ⟨m, b, hm, line⟩ := line_of_unit hx hy hr i
  obtain ⟨a, ha, hc, edge⟩ := first_point hm (hx i).1 (b := b) (d := E.lo i)
    (by rw [← line i]; exact (hy i).1)
  rw [← line i] at hc
  refine ⟨_, _, repeat_allowed hd hx hi ha, repeat_allowed he hy hi hc, ?_, ?_, ?_⟩
  · apply unit_of_line (repeat_allowed hd hx hi ha) hm (b := b)
    intro j
    by_cases hj : j ∈ A <;> simp [hj, line]
  · intro j hj k hk
    simp [hj, hk]
  · intro j hj
    simp only [Edge, ite_eq_left hj, (hd j hj i hi).1, (he j hj i hi).1]
    exact edge.imp Or.inl Or.inl

end PearsonSupport
