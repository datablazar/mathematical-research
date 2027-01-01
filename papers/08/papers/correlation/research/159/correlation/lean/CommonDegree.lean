import FaceDegree

/-!
# Pearson maxima and minima with one common rectangle

The main results are `common_rectangle` and `Common.endpoint`. The only
additional restriction on the data is `Common`. The proof uses a swap and
a two-column matrix factorization on the actual maximizing face.
-/

open Matrix Polynomial

noncomputable section
namespace PearsonFace

/-! ## Interchanging two entries in a common rectangle -/
section Common
variable {T : Type} {D E : Intervals T}

/-- All rows with a nonconstant coordinate have the same two intervals.
Completely fixed pairs may be arbitrary and may lie outside this rectangle. -/
def Common (D E : Intervals T) : Prop :=
  ∀ i j, (D.lo i < D.hi i ∨ E.lo i < E.hi i) → (D.lo j < D.hi j ∨ E.lo j < E.hi j) →
    D.lo i = D.lo j ∧ D.hi i = D.hi j ∧ E.lo i = E.lo j ∧ E.hi i = E.hi j

theorem Common.reflect (h : Common D E) : Common D E.reflect := by
  intro i j hi hj
  simp only [Intervals.reflect, neg_lt_neg_iff] at hi hj
  obtain ⟨a,b,c,d⟩ := h i j hi hj
  exact ⟨a,b,congrArg Neg.neg d,congrArg Neg.neg c⟩

variable [Fintype T] [DecidableEq T]

theorem interchange (x y : T → ℝ) (i j : T) :
    bil (K T) x y - bil (K T) x (y ∘ Equiv.swap i j) =
      Fintype.card T * ((x i - x j) * (y i - y j)) := by
  by_cases hij : i = j
  · simp [hij]
  have he (r : T) :
      x r * y r - x r * y (Equiv.swap i j r) =
        (if r = i then x i * (y i - y j) else 0) +
        (if r = j then x j * (y j - y i) else 0) := by
    by_cases hri : r = i
    · subst r
      simp [hij, mul_sub]
    by_cases hrj : r = j
    · subst r
      simp [Ne.symm hij, mul_sub]
    simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun r _ => he r)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  simp only [Fintype.sum_ite_eq'] at hs
  have hy := Equiv.sum_comp (Equiv.swap i j) y
  rw [K_formula, K_formula]
  simp only [Function.comp_apply, hy]
  linear_combination (Fintype.card T : ℝ) * hs

theorem no_inversion {x y : T → ℝ} (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (i j : T)
    (hlo : E.lo i = E.lo j) (hhi : E.hi i = E.hi j) :
    0 ≤ (x i - x j) * (y i - y j) := by
  have hswap : E.Allows (y ∘ Equiv.swap i j) := by
    intro r
    by_cases hri : r = i
    · subst r
      simpa [hlo, hhi] using hy j
    by_cases hrj : r = j
    · subst r
      simpa [hlo, hhi] using hy i
    simpa [Equiv.swap_apply_of_ne_of_ne hri hrj] using hy r
  have hv : bil (K T) (y ∘ Equiv.swap i j) (y ∘ Equiv.swap i j) = bil (K T) y y := by
    rw [K_formula, K_formula]
    simp only [Function.comp_apply, Equiv.sum_comp (Equiv.swap i j) y,
      Equiv.sum_comp (Equiv.swap i j) (fun r => y r * y r)]
  have hh : pearson x (y ∘ Equiv.swap i j) ≤ pearson x y := hm.2 ⟨_, _, hx, hswap, rfl⟩
  rw [pearson, pearson, hv, ratio, ratio,
    div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (mul_pos hx.scatter hy.scatter))] at hh
  have hn : (0 : ℝ) < Fintype.card T := by
    have : Nonempty T := ⟨i⟩
    exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_right ((interchange x y i j) ▸ sub_nonneg.mpr hh) hn

end Common

/-! ## Rank at most two on the attained face -/
section CommonRank
variable {T I J : Type} [Fintype T] [DecidableEq T]

theorem base_column (x y : T → ℚ) (i : I → T) (j : J → T) (a : I) :
    cross (basisMatrix x i) (basisMatrix y j) (some a) none =
      Fintype.card T * y (i a) - ∑ r, y r := by
  simp only [cross, Matrix.mul_apply, Matrix.transpose_apply]
  simp [basisMatrix, ite_mul, sub_mul, K, Finset.sum_sub_distrib]

theorem two_blocks [Fintype J] (x y : T → ℚ) (i : I → T) (j : J → T)
    (hd : ∀ a b, i a ≠ j b) (c : ℚ) (he : ∀ a, y (i a) = c) :
    (cross (basisMatrix x i) (basisMatrix y j)).rank ≤ 2 := by
  let B := cross (basisMatrix x i) (basisMatrix y j)
  let U : Matrix (Option I) (Fin 2) ℚ := Matrix.of fun a =>
    match a with
    | none => ![1, 0]
    | some _ => ![0, 1]
  let V : Matrix (Option J) (Fin 2) ℚ := Matrix.of fun b =>
    match b with
    | none => ![B none none, Fintype.card T * c - ∑ r, y r]
    | some d => ![B none (some d), -1]
  have hb : B = U * Vᵀ := by
    ext a b
    rw [Matrix.mul_apply]
    cases a <;> cases b <;> simp [U, V, Fin.sum_univ_succ, B,
      base_column, cross_block x y i j hd, he]
  rw [show cross (basisMatrix x i) (basisMatrix y j) = _ from hb]
  exact (rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)

variable {D E : Intervals T} {x y : T → ℝ}

omit [Fintype T] [DecidableEq T] in
theorem Intervals.Allows.on_edge (hx : D.Allows x) (i : T)
    (h : ¬ ((D.lo i : ℝ) < x i ∧ x i < D.hi i)) :
    x i = D.lo i ∨ x i = D.hi i := by
  rcases (hx i).1.eq_or_lt with he | he
  · exact Or.inl he.symm
  · exact Or.inr (le_antisymm (hx i).2 (le_of_not_gt (fun hu => h ⟨he,hu⟩)))

/-- If there is a free second entry, it lies on one vertical side. Swapping
forces all free first entries onto the same horizontal side. -/
theorem Common.rank (hc : Common D E) (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y))
    (hd : ∀ i : D.Free x, ∀ j : E.Free y, i.val ≠ j.val) :
    (cross (D.design x) (E.design y)).rank ≤ 2 := by
  rcases isEmpty_or_nonempty (E.Free y) with he | hj'
  · exact (Matrix.rank_le_card_width _).trans (by simp)
  obtain ⟨j⟩ := hj'
  have hj : ¬ ((D.lo j.val : ℝ) < x j.val ∧ x j.val < D.hi j.val) :=
    fun hf => hd ⟨j.val,hf⟩ j rfl
  have hfree (i : D.Free x) : ¬ ((E.lo i.val : ℝ) < y i.val ∧ y i.val < E.hi i.val) :=
    fun hf => hd i ⟨i.val,hf⟩ rfl
  have hs (i : D.Free x) := hc i.val j.val
    (Or.inl (Rat.cast_lt.mp (i.property.1.trans i.property.2)))
    (Or.inr (Rat.cast_lt.mp (j.property.1.trans j.property.2)))
  rcases hx.on_edge _ hj with hl | hu
  · refine two_blocks _ _ _ _ hd (E.hi j.val) ?_
    intro i
    obtain ⟨xl, _, yl, yu⟩ := hs i
    have hr := no_inversion hx hy hm i.val j.val yl yu
    have hp : 0 < x i.val - x j.val := by rw [hl, ← xl]; exact sub_pos.mpr i.property.1
    have hyj := sub_nonneg.mp (nonneg_of_mul_nonneg_right hr hp)
    apply Rat.cast_injective (α := ℝ)
    rw [hy.bound i.val (hfree i)]
    rcases hy.on_edge i.val (hfree i) with hh | hh
    · rw [hh, yl] at hyj
      exact (not_lt.mpr hyj j.property.1).elim
    · rw [hh, yu]
  · refine two_blocks _ _ _ _ hd (E.lo j.val) ?_
    intro i
    obtain ⟨_, xu, yl, yu⟩ := hs i
    have hr := no_inversion hx hy hm j.val i.val yl.symm yu.symm
    have hp : 0 < x j.val - x i.val := by rw [hu, ← xu]; exact sub_pos.mpr i.property.2
    have hyj := sub_nonneg.mp (nonneg_of_mul_nonneg_right hr hp)
    apply Rat.cast_injective (α := ℝ)
    rw [hy.bound i.val (hfree i)]
    rcases hy.on_edge i.val (hfree i) with hh | hh
    · rw [hh, yl]
    · rw [hh, yu] at hyj
      exact (not_lt.mpr hyj j.property.2).elim

end CommonRank

/-! ## Algebraic degree and attainment -/
section CommonBound
open IntermediateField
variable {T : Type} [Fintype T] [DecidableEq T] {D E : Intervals T}
    {x y : T → ℝ} {r : ℝ}

/-- A positive maximum below one is attained on a face with no doubly
free row. Its squared degree is bounded by the rank of the cross matrix. -/
theorem positive_face (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y))
    (hr : 0 < pearson x y) (ht : pearson x y ^ 2 < 1) :
    (∀ i : D.Free x, ∀ j : E.Free y, i.val ≠ j.val) ∧
      DegreeAtMost (pearson x y ^ 2) (cross (D.design x) (E.design y)).rank := by
  have hl := face_local hx hy hm
  have he := pearson_represent hx hy
  obtain ⟨hp,hq⟩ := hl.positive
  rw [he, ratio, lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hq)), zero_mul] at hr
  rw [he, ratio_sq hp hq] at ht ⊢
  obtain ⟨hd, hs⟩ := hl.certificate (cross_symm _) (cross_symm _) hr
  have ha := div_pos hr hp
  have hb := div_pos hr hq
  have hn : D.coord x ≠ 0 := by
    intro h
    have := congrFun h none
    simp [Intervals.coord] at this
  exact ⟨hd.disjoint ha ht (D.fixed_base x) (E.fixed_base y),
    hs.degree (D.fixed_base x).positive (E.fixed_base y).positive hn (mul_pos ha hb).ne'⟩

omit [Fintype T] [DecidableEq T] in
theorem square_rational (q : ℚ) (h : r ^ 2 = (q : ℝ)) : DegreeAtMost (r ^ 2) 2 := by
  change r ^ 2 = algebraMap ℚ ℝ q at h
  rw [DegreeAtMost, h, minpoly.eq_X_sub_C, natDegree_X_sub_C]
  exact ⟨isIntegral_algebraMap, by decide⟩

theorem Common.greatest_degree (hc : Common D E) (hm : IsGreatest (values D E) r) :
    DegreeAtMost (r ^ 2) 2 := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hm.1
  rcases lt_trichotomy (pearson x y) 0 with hr | hr | hr
  · have hl := face_local hx hy hm
    obtain ⟨hp,hq⟩ := hl.positive
    rw [pearson_represent hx hy] at hr ⊢
    rw [ratio, div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hq)), zero_mul] at hr
    have : IsEmpty (D.Free x) := hl.no_free hr (D.fixed_base x).positive rfl
    have : IsEmpty (E.Free y) := hl.flip.no_free (by rwa [bil_flip]) (E.fixed_base y).positive rfl
    let G := cross (D.design x) (D.design x)
    let H := cross (E.design y) (E.design y)
    let B := cross (D.design x) (E.design y)
    refine square_rational (B none none / G none none * (B none none / H none none)) ?_
    rw [ratio_sq hp hq, bil_corner B rfl rfl, bil_corner G rfl rfl, bil_corner H rfl rfl]
    push_cast
    rfl
  · exact square_rational 0 (by simp [hr])
  have hu : pearson x y ^ 2 ≤ 1 := K_cauchy x y hx.scatter hy.scatter
  rcases hu.eq_or_lt with he | he
  · exact square_rational 1 (by simpa using he)
  obtain ⟨hd, hs⟩ := positive_face hx hy hm hr he
  exact hs.mono (hc.rank hx hy hm hd)

structure CommonFacts (D E : Intervals T) (r : ℝ) : Prop where
  square : DegreeAtMost (r ^ 2) 2
  signed : DegreeAtMost (r * |r|) 2
  degree : DegreeAtMost r 4
  field_degree : Module.finrank ℚ ℚ⟮r ^ 2⟯ ≤ 2
  signed_mem : r * |r| ∈ ℚ⟮r ^ 2⟯
  witness : AttainedIn D E r ℚ⟮r ^ 2⟯
  field_iff : ∀ L : IntermediateField ℚ ℝ, AttainedIn D E r L ↔ r ^ 2 ∈ L
  four : 4 ≤ (minpoly ℚ r).natDegree → 5 ≤ Fintype.card T ∧ 2 ≤ movableCount D E

theorem Common.endpoint (hc : Common D E)
    (hm : IsLeast (values D E) r ∨ IsGreatest (values D E) r) :
    CommonFacts D E r := by
  have h := PearsonFace.endpoint hm
  have hs : DegreeAtMost (r ^ 2) 2 := by
    rcases hm with hl | hg
    · simpa using hc.reflect.greatest_degree (least_reflect hl)
    · exact hc.greatest_degree hg
  refine ⟨hs, ?_, hs.of_square, (adjoin.finrank hs.1).le.trans hs.2, h.signed_mem,
    h.witness, h.field_iff, h.four⟩
  rcases le_total 0 r with hp | hn
  · rw [abs_of_nonneg hp, ← sq]; exact hs
  · rw [abs_of_nonpos hn, mul_neg, ← sq]; exact hs.neg

/-- The common rectangle may be a segment or a point. Fixed pairs are
unrestricted apart from the two distinct fixed entries in each column. -/
theorem common_rectangle (D E : Intervals T) (hc : Common D E) :
    ∃ a b : ℝ, a ≤ b ∧ values D E = Set.Icc a b ∧
      CommonFacts D E a ∧ CommonFacts D E b := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := endpoints D E
  exact ⟨a, b, ha.2 hb.1, interval_values ha hb, hc.endpoint (Or.inl ha),
    hc.endpoint (Or.inr hb)⟩

end CommonBound

#print axioms common_rectangle
#print axioms Common.endpoint
#print axioms Common.rank
#print axioms positive_face

end PearsonFace
