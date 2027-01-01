import SupportBase

/-! Positive nonunit maxima on a common rectangle. The argument only uses
shared intervals within the specified group, and allows a segment or a point. -/

noncomputable section
namespace PearsonSupport
open PearsonFace

section Helpers
variable {T : Type} {D E : Intervals T} {A : Finset T} {x y : T → ℝ}

section Maximum
variable [Fintype T] [DecidableEq T]

private theorem exchange_columns (x y : T → ℝ) : pearson y x = pearson x y := by
  rw [pearson, pearson, K_symm y x, ratio_flip]

/-- An isolated tie would allow averaging the second entries. This preserves
the numerator and strictly reduces the second scatter. -/
private theorem tie (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : 0 < pearson x y)
    (i j : T) (hlo : E.lo i = E.lo j) (hhi : E.hi i = E.hi j)
    (he : x i = x j) : y i = y j := by
  by_contra hne
  let z := y ∘ Equiv.swap i j
  let m := (2⁻¹ : ℝ) • (y + z)
  have hz : E.Allows z := by
    intro k
    by_cases hki : k = i
    · subst k
      simpa [z, hlo, hhi] using hy j
    by_cases hkj : k = j
    · subst k
      simpa [z, hlo, hhi] using hy i
    simpa [z, Equiv.swap_apply_of_ne_of_ne hki hkj] using hy k
  have ha : E.Allows m := by
    intro k
    simp only [m, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    constructor <;> linarith only [(hy k).1, (hy k).2, (hz k).1, (hz k).2]
  have hf : bil (K T) x m = bil (K T) x y := by
    have hs := interchange x y i j
    rw [he, sub_self, zero_mul, mul_zero] at hs
    unfold m z
    rw [bil_smul_right, bil_add_right, ← sub_eq_zero.mp hs]
    ring
  have hv : bil (K T) z z = bil (K T) y y := by
    rw [K_formula, K_formula]
    simp only [z, Function.comp_apply, Equiv.sum_comp (Equiv.swap i j) y,
      Equiv.sum_comp (Equiv.swap i j) (fun r => y r * y r)]
  have hn : (0 : ℝ) < Fintype.card T := by
    have : Nonempty T := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  have hdrop : bil (K T) m m < bil (K T) y y := by
    have hs : 0 < bil (K T) y y - bil (K T) y z := by
      rw [interchange y y i j, ← sq]
      exact mul_pos hn (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    simp only [m, bil_smul_left, bil_smul_right, bil_add_left, bil_add_right, hv, K_symm z y]
    linarith only [hs]
  have hmax : pearson x m ≤ pearson x y := hm.2 ⟨_, _, hx, ha, rfl⟩
  rw [pearson, ratio, lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hx.scatter hy.scatter)),
    zero_mul] at hr
  rw [pearson, pearson, hf] at hmax
  have hp := mul_pos hx.scatter ha.scatter
  exact (not_lt.mpr hmax) (div_lt_div_of_pos_left hr (Real.sqrt_pos.mpr hp)
    (Real.sqrt_lt_sqrt hp.le (mul_lt_mul_of_pos_left hdrop hx.scatter)))

private theorem strict_order (hd : Shared D A) (he : Shared E A)
    (hx : D.Allows x) (hy : E.Allows y) (hm : IsGreatest (values D E) (pearson x y))
    (hr : 0 < pearson x y) : Strict A x y := by
  have hm' : IsGreatest (values E D) (pearson y x) := by
    refine ⟨⟨_, _, hy, hx, rfl⟩, ?_⟩
    rintro _ ⟨v, u, hv, hu, rfl⟩
    rw [exchange_columns u v, exchange_columns x y]
    exact hm.2 ⟨_, _, hu, hv, rfl⟩
  intro i hi j hj hne
  obtain ⟨lo, up⟩ := he i hi j hj
  apply lt_of_le_of_ne' (no_inversion hx hy hm i j lo up)
  intro hz
  apply hne
  rcases mul_eq_zero.mp hz with h | h
  · have hxy := sub_eq_zero.mp h
    exact Prod.ext hxy (tie hx hy hm hr i j lo up hxy)
  · have hxy := sub_eq_zero.mp h
    have hr' : 0 < pearson y x := by rwa [exchange_columns]
    obtain ⟨lo', up'⟩ := hd i hi j hj
    exact Prod.ext (tie hy hx hm' hr' i j lo' up' hxy) hxy

end Maximum

/-- A strictly ordered boundary point is first or last in the first column.
On a horizontal edge this follows by transferring the second-column order. -/
private theorem extreme (hd : Shared D A) (he : Shared E A)
    (hx : D.Allows x) (hy : E.Allows y) (hb : Boundary D E A x y)
    (hs : Strict A x y) (i : T) (hi : i ∈ A) :
    (∀ j ∈ A, x i ≤ x j) ∨ (∀ j ∈ A, x j ≤ x i) := by
  have transfer (a : T) (ha : a ∈ A) (b : T) (hb' : b ∈ A)
      (hle : y a ≤ y b) : x a ≤ x b := by
    by_cases h : (x b, y b) = (x a, y a)
    · exact (congrArg Prod.fst h).symm.le
    exact (sub_pos.mp (pos_of_mul_pos_left (hs b hb' a ha h) (sub_nonneg.mpr hle))).le
  rcases hb i hi with (h | h) | (h | h)
  · left
    intro j hj
    rw [h, (hd i hi j hj).1]
    exact (hx j).1
  · right
    intro j hj
    rw [h, (hd i hi j hj).2]
    exact (hx j).2
  · left
    intro j hj
    apply transfer i hi j hj
    rw [h, (he i hi j hj).1]
    exact (hy j).1
  · right
    intro j hj
    apply transfer j hj i hi
    rw [h, (he i hi j hj).2]
    exact (hy j).2

private theorem boundary_two (hd : Shared D A) (he : Shared E A)
    (hx : D.Allows x) (hy : E.Allows y) (hb : Boundary D E A x y)
    (hs : Strict A x y) : Two A x y := by
  have same (i : T) (hi : i ∈ A) (j : T) (hj : j ∈ A)
      (hij : x i ≤ x j) (hji : x j ≤ x i) : (x i, y i) = (x j, y j) := by
    by_contra hne
    have hp := hs i hi j hj hne
    rw [le_antisymm hij hji, sub_self, zero_mul] at hp
    exact lt_irrefl _ hp
  intro i hi j hj k hk
  have ends := extreme hd he hx hy hb hs
  rcases ends i hi with a | a <;> rcases ends j hj with b | b
  · exact Or.inl (same i hi j hj (a j hj) (b i hi))
  · rcases ends k hk with c | c
    · exact Or.inr (Or.inl (same i hi k hk (a k hk) (c i hi)))
    · exact Or.inr (Or.inr (same j hj k hk (c j hj) (b k hk)))
  · rcases ends k hk with c | c
    · exact Or.inr (Or.inr (same j hj k hk (b k hk) (c j hj)))
    · exact Or.inr (Or.inl (same i hi k hk (c i hi) (a k hk)))
  · exact Or.inl (same i hi j hj (b i hi) (a j hj))

end Helpers

variable {T : Type} [Fintype T] [DecidableEq T]
    {D E : Intervals T} {A : Finset T} {x y : T → ℝ}

/-- Every positive nonunit maximiser uses at most two distinct locations
in the group. Both lie on the boundary and are strictly ordered if distinct. -/
theorem positive_support (hd : Shared D A) (he : Shared E A)
    (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : 0 < pearson x y)
    (ht : pearson x y ^ 2 < 1) : Boundary D E A x y ∧ Strict A x y ∧ Two A x y := by
  have disjoint := (positive_face hx hy hm hr ht).1
  have hb : Boundary D E A x y := by
    intro i _
    by_cases h : (D.lo i : ℝ) < x i ∧ x i < D.hi i
    · exact Or.inr (hy.on_edge i fun h' => disjoint ⟨i, h⟩ ⟨i, h'⟩ rfl)
    · exact Or.inl (hx.on_edge i h)
  have hs := strict_order hd he hx hy hm hr
  exact ⟨hb, hs, boundary_two hd he hx hy hb hs⟩

#print axioms positive_support

end PearsonSupport
