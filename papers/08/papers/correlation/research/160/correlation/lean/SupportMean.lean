import SupportBase

/-!
# Why the observed mean suffices

At a nonpositive maximum Cauchy gives one supporting linear inequality
per column, for every feasible replacement. Swapping the columns gives
the other inequality. If a corner has a higher first coordinate and a
lower second coordinate available elsewhere among the additions, the
mean test forces equality in Cauchy, contradicting the exchange order.
This proof uses finite replacements, without taking a one-sided derivative.
-/
noncomputable section
namespace PearsonSupport
open PearsonFace
variable {T : Type} [Fintype T] [DecidableEq T]
variable {D E : Intervals T} {A : Finset T} {x y : T → ℝ}

private abbrev B (x y : T → ℝ) := bil (K T) x y
private def dev (x : T → ℝ) (i : T) := (Fintype.card T : ℝ) * x i - ∑ j, x j

private lemma scalar_support {F P Q H R U : ℝ} (hp : 0 < P) (hq : 0 < Q) (hr : 0 < R)
    (hmax : ratio H R Q ≤ ratio F P Q) (hs : ratio F P Q ≤ 0)
    (hc : ratio U R P ^ 2 ≤ 1) : P * H ≤ F * U := by
  have hp' := Real.sqrt_pos.mpr hp
  have hq' := Real.sqrt_pos.mpr hq
  have hr' := Real.sqrt_pos.mpr hr
  have hf : F ≤ 0 := by
    rwa [ratio, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hq)), zero_mul] at hs
  have hu : U ≤ Real.sqrt R * Real.sqrt P := by
    rw [ratio, Real.sqrt_mul hr.le] at hc
    have h : U / (Real.sqrt R * Real.sqrt P) ≤ 1 := by nlinarith only [hc]
    rwa [div_le_iff₀ (mul_pos hr' hp'), one_mul] at h
  rw [ratio, ratio, Real.sqrt_mul hr.le, Real.sqrt_mul hp.le,
    div_le_div_iff₀ (mul_pos hr' hq') (mul_pos hp' hq'), ← mul_assoc, ← mul_assoc,
    mul_le_mul_iff_left₀ hq'] at hmax
  have h := mul_le_mul_of_nonneg_right hmax hp'.le
  rw [mul_assoc H, Real.mul_self_sqrt hp.le, mul_comm H, mul_assoc F] at h
  exact h.trans (mul_le_mul_of_nonpos_left hu hf)

private lemma column_flip (x y : T → ℝ) : pearson x y = pearson y x := by
  rw [pearson, pearson, K_symm x y, ratio_flip]

private lemma flip_max (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) :
    IsGreatest (values E D) (pearson y x) := by
  refine ⟨⟨_, _, hy, hx, rfl⟩, ?_⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  rw [column_flip u v, column_flip y x]
  exact hm.2 ⟨_, _, hv, hu, rfl⟩

private lemma replacement (hd : Shared D A) (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : pearson x y ≤ 0)
    {i j : T} (hi : i ∈ A) (hj : j ∈ A) :
    (x j - x i) * (B x x * dev y i - B x y * dev x i) ≤ 0 := by
  let z : T → ℝ := fun r => if r=i then x j-x i else 0
  have hz : D.Allows (x+z) := by
    intro r
    by_cases e : r=i
    · subst r
      obtain ⟨lo,up⟩ := hd _ hi _ hj
      simpa [z, lo, up] using hx j
    · simpa [z, e] using hx r
  have bilin (v : T → ℝ) : bil (K T) z v = (x j - x i) * dev v i := by
    simp [K_formula, dev, z, ite_mul]
    ring
  have h := scalar_support hx.scatter hy.scatter hz.scatter
    (hm.2 ⟨_, _, hz, hy, rfl⟩) hr (K_cauchy _ _ hz.scatter hx.scatter)
  rw [bil_add_left, bil_add_left, bilin, bilin] at h
  unfold B
  linarith only [h]

private lemma strict_low (hd : Shared D A) (hm : MeanInside D A) (hx : D.Allows x)
    {i j : T} (hi : i ∈ A) (hj : j ∈ A) (ei : Edge D x i) (lt : x i < x j) :
    dev x i < 0 := by
  have lo : x i = D.lo i := ei.resolve_right fun up => by
    rw [up, (hd _ hi _ hj).2] at lt
    exact (hx j).2.not_gt lt
  have ha : ∑ _ ∈ A, x i < ∑ t ∈ A, x t := by
    apply Finset.sum_lt_sum _ ⟨j,hj,lt⟩
    intro t ht
    rw [lo, (hd _ hi _ ht).1]
    exact (hx t).1
  have h := add_lt_add_of_lt_of_le ha (hm x hx i hi).1
  rw [Finset.sum_add_sum_compl, Finset.sum_const, nsmul_eq_mul, ← lo,
    ← add_mul, ← Nat.cast_add, Finset.card_add_card_compl] at h
  exact sub_neg.mpr h

private lemma strict_high (hd : Shared D A) (hm : MeanInside D A) (hx : D.Allows x)
    {i j : T} (hi : i ∈ A) (hj : j ∈ A) (ei : Edge D x i) (gt : x j < x i) :
    0 < dev x i := by
  have up : x i = D.hi i := ei.resolve_left fun lo => by
    rw [lo, (hd _ hi _ hj).1] at gt
    exact (hx j).1.not_gt gt
  have ha : ∑ t ∈ A, x t < ∑ _ ∈ A, x i := by
    apply Finset.sum_lt_sum _ ⟨j,hj,gt⟩
    intro t ht
    rw [up, (hd _ hi _ ht).2]
    exact (hx t).2
  have h := add_lt_add_of_lt_of_le ha (hm x hx i hi).2
  rw [Finset.sum_add_sum_compl, Finset.sum_const, nsmul_eq_mul, ← up,
    ← add_mul, ← Nat.cast_add, Finset.card_add_card_compl] at h
  exact sub_pos.mpr h

private lemma no_elbow (hd : Shared D A) (he : Shared E A)
    (mx : MeanInside D A) (my : MeanInside E A)
    (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : pearson x y ≤ 0)
    (hc : Corners D E A x y) {i j l : T} (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A)
    (lt : x i < x j) (gt : y l < y i) : False := by
  have low := strict_low hd mx hx hi hj (hc i hi).1 lt
  have high := strict_high he my hy hi hl (hc i hi).2 gt
  have hf : B x y ≤ 0 := by
    rwa [pearson, ratio, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hx.scatter hy.scatter)),
      zero_mul] at hr
  have e1 := replacement hd hx hy hm hr hi hj
  have e2 := replacement he hy hx (flip_max hx hy hm) ((column_flip y x).trans_le hr) hi hl
  rw [show B y x = B x y from K_symm _ _] at e2
  have p := sub_nonpos.mp (nonpos_of_mul_nonpos_right e1 (sub_pos.mpr lt))
  have q := sub_nonneg.mp (nonneg_of_mul_nonpos_right e2 (sub_neg.mpr gt))
  have hneg : B x y < 0 := lt_of_le_of_ne hf (fun e => by
    rw [e, zero_mul] at p
    exact (mul_pos hx.scatter high).not_ge p)
  have sq : B x x * B y y ≤ B x y * B x y := by
    apply le_of_mul_le_mul_right _ high
    linarith only [mul_le_mul_of_nonneg_left p hy.scatter.le, mul_le_mul_of_nonpos_left q hf]
  have hz := K_nonneg (B x x • y + (-B x y) • x)
  have hz' : bil (K T) (B x x • y + (-B x y) • x) (B x x • y + (-B x y) • x) = 0 := by
    refine le_antisymm ?_ hz
    have hh := mul_le_mul_of_nonneg_left sq hx.scatter.le
    unfold B at *
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, K_symm y x]
    linarith only [hh]
  have eq := K_zero hz' i j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at eq
  obtain ⟨lo,up⟩ := he _ hj _ hi
  have s := no_inversion hx hy hm j i lo up
  have le := sub_nonneg.mp (nonneg_of_mul_nonneg_right s (sub_pos.mpr lt))
  linarith only [eq, mul_nonneg hx.scatter.le (sub_nonneg.mpr le),
    mul_neg_of_neg_of_pos hneg (sub_pos.mpr lt)]

omit [Fintype T] [DecidableEq T] in
private lemma pigeon (hd : Shared D A) (h : ∀ i ∈ A, Edge D x i)
    {i j l : T} (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A) :
    x i = x j ∨ x i = x l ∨ x j = x l := by
  have ei := h i hi
  have ej := h j hj
  have el := h l hl
  unfold Edge at *
  obtain ⟨h1,h2⟩ := hd _ hi _ hj
  obtain ⟨h3,h4⟩ := hd _ hi _ hl
  rw [← h1, ← h2] at ej
  rw [← h3, ← h4] at el
  grind

/-- Under the two mean constraints, any optimal set of corners at
a nonpositive maximum uses at most two added locations. -/
theorem mean_corners (hd : Shared D A) (he : Shared E A)
    (mx : MeanInside D A) (my : MeanInside E A)
    (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : pearson x y ≤ 0)
    (hc : Corners D E A x y) : Two A x y := by
  have hf : Corners E D A y x := fun i hi => (hc i hi).symm
  have right := @no_elbow T _ _ D E A x y hd he mx my hx hy hm hr hc
  have left := @no_elbow T _ _ E D A y x he hd my mx hy hx (flip_max hx hy hm)
    ((column_flip y x).trans_le hr) hf
  have merge {i j l : T} (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A)
      (eq : x i = x j) : (x i,y i) = (x j,y j) ∨ x i = x l := by
    rcases lt_trichotomy (y i) (y j) with h | h | h
    · right
      exact le_antisymm (le_of_not_gt fun ht => left hi hj hl h ht)
        (le_of_not_gt fun ht => right hj hl hi (eq ▸ ht) h)
    · exact Or.inl (Prod.ext eq h)
    · right
      exact le_antisymm (le_of_not_gt fun ht => left hj hi hl h (eq ▸ ht))
        (le_of_not_gt fun ht => right hi hl hj ht h)
  intro i hi j hj l hl
  have py := pigeon he (fun t ht => (hc t ht).2) hi hj hl
  rcases pigeon hd (fun t ht => (hc t ht).1) hi hj hl with h | h | h
  · rcases merge hi hj hl h with e | e
    · exact Or.inl e
    grind
  · rcases merge hi hl hj h with e | e
    · exact Or.inr (Or.inl e)
    grind
  · rcases merge hj hl hi h with e | e
    · exact Or.inr (Or.inr e)
    grind

end PearsonSupport
