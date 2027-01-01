import SupportBase

/-! A strictly negative Pearson maximum forces every coordinate to an
endpoint. At a zero maximum the entire maximizing face has zero numerator,
so it contains a maximizing corner. In a shared rectangle the swap
inequality reduces the four possible corners to at most three. -/

noncomputable section
namespace PearsonSupport
open PearsonFace Matrix

variable {T : Type} [Fintype T] [DecidableEq T] {D E : Intervals T}
  {A : Finset T} {x y : T → ℝ}

omit [Fintype T] [DecidableEq T] in
/-- The two off-diagonal corners cannot both occur unless a side collapses.
Use explicit three-element covers so segments and points are included. -/
private theorem ordered_corner_card (hd : Shared D A) (he : Shared E A)
    (hc : Corners D E A x y) (ho : Ordered A x y) :
    (A.image (fun i => (x i, y i))).card ≤ 3 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  let a : ℝ := D.lo r
  let b : ℝ := D.hi r
  let c : ℝ := E.lo r
  let d : ℝ := E.hi r
  have hab : a ≤ b := Rat.cast_le.mpr (D.valid r)
  have hcd : c ≤ d := Rat.cast_le.mpr (E.valid r)
  have box (i : T) (hi : i ∈ A) :
      (x i = a ∨ x i = b) ∧ (y i = c ∨ y i = d) := by
    obtain ⟨hx, hy⟩ := hc i hi
    unfold Edge at hx hy
    rw [(hd i hi r hr).1, (hd i hi r hr).2] at hx
    rw [(he i hi r hr).1, (he i hi r hr).2] at hy
    exact ⟨hx, hy⟩
  by_cases h : ∃ j ∈ A, x j = a ∧ y j = d
  · obtain ⟨j, hj, hjx, hjy⟩ := h
    refine le_trans (Finset.card_le_card (t := {(a,c),(a,d),(b,d)}) ?_) Finset.card_le_three
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx | hx, hy | hy⟩ := box i hi <;> rw [hx, hy]
    · simp
    · simp
    · rcases hab.eq_or_lt with ha | ha
      · simp [ha]
      have hm := ho i hi j hj
      rw [hx, hy, hjx, hjy] at hm
      have eq := le_antisymm hcd (sub_nonneg.mp (nonneg_of_mul_nonneg_right hm (sub_pos.mpr ha)))
      simp [eq]
    · simp
  · refine le_trans (Finset.card_le_card (t := {(a,c),(b,c),(b,d)}) ?_) Finset.card_le_three
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx | hx, hy | hy⟩ := box i hi <;> rw [hx, hy]
    · simp
    · exact (h ⟨i, hi, hx, hy⟩).elim
    · simp
    · simp

/-- Every maximizer is a corner when the maximum is strictly negative. -/
theorem negative_corners (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : pearson x y < 0) :
    Corners D E A x y := by
  have hl := face_local hx hy hm
  obtain ⟨hp, hq⟩ := hl.positive
  rw [pearson_represent hx hy, ratio,
    div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hq)), zero_mul] at hr
  have h₁ : IsEmpty (D.Free x) := hl.no_free hr (D.fixed_base x).positive rfl
  have h₂ : IsEmpty (E.Free y) :=
    hl.flip.no_free (by rwa [bil_flip]) (E.fixed_base y).positive rfl
  intro i _
  exact ⟨hx.on_edge i (fun hi => h₁.false ⟨i, hi⟩), hy.on_edge i (fun hi => h₂.false ⟨i, hi⟩)⟩

/-- Keep the fixed entries of the current face and put every free entry
at its lower bound, in the homogeneous coordinates of that same face. -/
private theorem face_corner (hx : D.Allows x) :
    ∃ w : Option (D.Free x) → ℝ, 0 < w none ∧ D.Allows (D.normalize x w) ∧
      ∀ i, Edge D (D.normalize x w) i := by
  let w : Option (D.Free x) → ℝ
    | none => 1
    | some i => D.lo i.val
  have hw : w none = 1 := rfl
  have row (r : T) : ((D.lo r : ℝ) ≤ D.normalize x w r ∧ D.normalize x w r ≤ D.hi r) ∧
      Edge D (D.normalize x w) r := by
    unfold Edge
    rw [Intervals.normalize, hw, inv_one, one_smul]
    by_cases hr : (D.lo r : ℝ) < x r ∧ x r < D.hi r
    · have h := free_entry (D.base x) (fun i : D.Free x => i.val) w ⟨r, hr⟩ Subtype.val_injective
      have hr' : (realify (D.design x) *ᵥ w) r = D.lo r := by
        simpa [Intervals.design, Intervals.base, hr, w] using h
      rw [hr']
      exact ⟨D.feasible r, Or.inl rfl⟩
    · have h : ∀ i : D.Free x, r ≠ i.val := by
        rintro ⟨s, hs⟩ he
        change r = s at he
        exact hr (he.symm ▸ hs)
      rw [Intervals.design, fixed_entry _ _ _ r h, hw, mul_one, hx.bound r hr]
      exact ⟨hx r, hx.on_edge r hr⟩
  exact ⟨w, one_pos, fun r => (row r).1, fun r => (row r).2⟩

private theorem zero_corners (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : pearson x y = 0) :
    ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = pearson x y ∧ Corners D E A u v := by
  have hl := face_local hx hy hm
  obtain ⟨hp, hq⟩ := hl.positive
  obtain ⟨w, hw, hu, h₁⟩ := face_corner hx
  obtain ⟨z, hz, hv, h₂⟩ := face_corner hy
  refine ⟨_, _, hu, hv, ?_, fun i _ => ⟨h₁ i, h₂ i⟩⟩
  rw [hr, pearson_normalize hw hz]
  rw [pearson_represent hx hy, ratio, div_eq_zero_iff] at hr
  have hf := hr.resolve_right (Real.sqrt_pos.mpr (mul_pos hp hq)).ne'
  rw [hl.zero_form hf, ratio, zero_div]

/-- A nonpositive maximum has an ordered corner witness using at most
three distinct pairs on any specified group with shared bounds. -/
theorem nonpositive_support (hd : Shared D A) (he : Shared E A)
    (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : pearson x y ≤ 0) :
    ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = pearson x y ∧ Corners D E A u v ∧
      Ordered A u v ∧ (A.image (fun i => (u i, v i))).card ≤ 3 := by
  have hw : ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = pearson x y ∧ Corners D E A u v := by
    rcases hr.eq_or_lt with h | h
    · exact zero_corners hx hy hm h
    · exact ⟨x, y, hx, hy, rfl, negative_corners hx hy hm h⟩
  obtain ⟨u, v, hu, hv, hval, hc⟩ := hw
  have hm' : IsGreatest (values D E) (pearson u v) := hval.symm ▸ hm
  have ho : Ordered A u v := fun i hi j hj =>
    no_inversion hu hv hm' i j (he i hi j hj).1 (he i hi j hj).2
  exact ⟨u, v, hu, hv, hval, hc, ho, ordered_corner_card hd he hc ho⟩

end PearsonSupport
