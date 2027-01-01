import CommonDegree

/-!
# A degree-four Pearson maximum with five records

The entry point is `degree_four`, and `maximizing_iff` characterizes every
maximizing completion. After excluding doubly free rows we check explicit
polynomial inequalities on all ten unordered pairs of closed sides.
-/

noncomputable section
namespace PearsonFive

open PearsonFace Polynomial

/-! ## Observations, bounds and moments -/

abbrev Column := Fin 5 → ℝ

def D : Intervals (Fin 5) where
  lo := ![-1, 0, 1, -1, -1]
  hi := ![-1, 0, 1,  2,  2]
  valid i := by fin_cases i <;> norm_num
  fixed := ⟨0, 2, rfl, rfl, by norm_num⟩

def E : Intervals (Fin 5) where
  lo := ![-1, -1, 1, -2, -2]
  hi := ![-1, -1, 1,  1,  1]
  valid i := by fin_cases i <;> norm_num
  fixed := ⟨0, 2, rfl, rfl, by norm_num⟩

theorem common : Common D E := by
  intro i j hi hj
  fin_cases i <;> fin_cases j <;> norm_num [D, E] at *

theorem size : Fintype.card (Fin 5) = 5 ∧ movableCount D E = 2 := by
  rw [Fintype.card_fin]
  have h : Finset.univ.filter
      (fun i => D.lo i < D.hi i ∨ E.lo i < E.hi i) = ({3, 4} : Finset (Fin 5)) := by
    ext i
    rw [Finset.mem_filter]
    fin_cases i <;> norm_num [D, E]
  unfold movableCount Movable
  rw [Fintype.card_subtype, h]
  decide

theorem observed_inside :
    ∀ i : Fin 5, D.lo i = D.hi i → E.lo i = E.hi i →
      D.lo i ∈ Set.Icc (-1) 2 ∧ E.lo i ∈ Set.Icc (-2) 1 := by
  intro i
  fin_cases i <;> norm_num [D, E]

def xs (a b : ℝ) : Column := ![-1, 0, 1, a, b]
def ys (c d : ℝ) : Column := ![-1, -1, 1, c, d]

theorem rows {x y : Column} (hx : D.Allows x) (hy : E.Allows y) :
    x = xs (x 3) (x 4) ∧ y = ys (y 3) (y 4) := by
  constructor
  · funext i
    have h := hx i
    fin_cases i <;> first | rfl | (norm_num [D, xs] at h ⊢; linarith)
  · funext i
    have h := hy i
    fin_cases i <;> first | rfl | (norm_num [E, ys] at h ⊢; linarith)

theorem allowed_x {a b : ℝ} :
    D.Allows (xs a b) ↔ a ∈ Set.Icc (-1) 2 ∧ b ∈ Set.Icc (-1) 2 := by
  constructor
  · intro h
    simpa [D, xs] using And.intro (h 3) (h 4)
  · intro h i
    fin_cases i <;> norm_num [D, xs] <;> first | exact h.1 | exact h.2

theorem allowed_y {c d : ℝ} :
    E.Allows (ys c d) ↔ c ∈ Set.Icc (-2) 1 ∧ d ∈ Set.Icc (-2) 1 := by
  constructor
  · intro h
    simpa [E, ys] using And.intro (h 3) (h 4)
  · intro h i
    fin_cases i <;> norm_num [E, ys] <;> first | exact h.1 | exact h.2

def P (a b : ℝ) := 10 + 4*a^2 + 4*b^2 - 2*a*b
def Q (c d : ℝ) := 14 + 4*c^2 + 4*d^2 - 2*c*d + 2*c + 2*d
def F (a b c d : ℝ) := 10 + a + b + 4*a*c + 4*b*d - a*d - b*c

theorem P_formula (a b : ℝ) : bil (K (Fin 5)) (xs a b) (xs a b) = P a b := by
  simp [K_formula, xs, Fin.sum_univ_succ, P]
  ring

theorem Q_formula (c d : ℝ) : bil (K (Fin 5)) (ys c d) (ys c d) = Q c d := by
  simp [K_formula, ys, Fin.sum_univ_succ, Q]
  ring

theorem F_formula (a b c d : ℝ) : bil (K (Fin 5)) (xs a b) (ys c d) = F a b c d := by
  simp [K_formula, xs, ys, Fin.sum_univ_succ, F]
  ring

theorem P_pos (a b : ℝ) : 0 < P a b := by
  rw [show P a b = 10 + 3*a^2 + 3*b^2 + (a-b)^2 by unfold P; ring]
  positivity

theorem Q_pos (c d : ℝ) : 0 < Q c d := by
  rw [show Q c d = 40/3 + 3*(c+1/3)^2 + 3*(d+1/3)^2 + (c-d)^2 by unfold Q; ring]
  positivity

theorem corr (a b c d : ℝ) :
    pearson (xs a b) (ys c d) = F a b c d / Real.sqrt (P a b * Q c d) := by
  rw [pearson, P_formula, Q_formula, F_formula, ratio]

theorem corr_sq (a b c d : ℝ) :
    pearson (xs a b) (ys c d) ^ 2 = F a b c d ^ 2 / (P a b * Q c d) := by
  rw [corr, div_pow, Real.sq_sqrt (mul_pos (P_pos _ _) (Q_pos _ _)).le]

/-- A nonzero vector of regression residuals is forced by the old observations. -/
theorem nonunit (a b c d : ℝ) : pearson (xs a b) (ys c d) ^ 2 < 1 := by
  let w := P a b • ys c d + (-F a b c d) • xs a b
  have hp := P_pos a b
  have hn : 0 < bil (K (Fin 5)) w w := by
    refine lt_of_le_of_ne (K_nonneg w) ?_
    intro he
    have h := K_zero he.symm 0 1
    have h' := K_zero he.symm 1 2
    norm_num [w, xs, ys] at h h'
    linarith only [hp, h, h']
  unfold w at hn
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, K_symm (ys c d) (xs a b),
    P_formula, Q_formula, F_formula] at hn
  rw [corr_sq, div_lt_iff₀ (mul_pos hp (Q_pos _ _))]
  exact lt_of_mul_lt_mul_left (by linarith only [hn]) hp.le

/-! ## The positive candidate, its square and algebraic degrees -/

def s := (10 + Real.sqrt 89) / 22
def U := (Real.sqrt 89 - 3) / 5
def V := (3 - Real.sqrt 89) / 4

theorem root_eq : Real.sqrt 89 ^ 2 = 89 := Real.sq_sqrt (by norm_num)

theorem root_bounds : 47/5 < Real.sqrt 89 ∧ Real.sqrt 89 < 10 := by
  constructor <;> nlinarith [root_eq, Real.sqrt_nonneg 89]

theorem s_bounds : 22/25 < s ∧ s < 1 := by
  unfold s
  constructor <;> linarith [root_bounds.1, root_bounds.2]

theorem s_pos : 0 < s := lt_trans (by norm_num) s_bounds.1

theorem witness_bounds : U ∈ Set.Ioo (-1) 2 ∧ V ∈ Set.Ioo (-2) 1 := by
  unfold U V
  exact ⟨⟨by linarith [root_bounds.1], by linarith [root_bounds.2]⟩,
    ⟨by linarith [root_bounds.2], by linarith [root_bounds.1]⟩⟩

theorem s_eq : 44*s^2 - 40*s + 1 = 0 := by
  unfold s
  linear_combination root_eq / 11

def p : ℚ[X] := X ^ 2 - (C (40 / 44) * X - C (1 / 44))

theorem p_monic : p.Monic := by
  unfold p
  apply monic_X_pow_sub
  compute_degree!

theorem p_degree : p.natDegree = 2 := by
  unfold p
  compute_degree!

theorem p_irreducible : Irreducible p := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [p_degree]; decide
  intro q h
  simp only [IsRoot.def, p, eval_sub, eval_pow, eval_X, eval_C, eval_mul] at h
  have hn : ¬ IsSquare (89 : ℚ) := by norm_num
  exact hn ⟨22*q - 10, by linarith only [h]⟩

theorem p_norm : Algebra.norm ℚ (AdjoinRoot.root p) = 1 / 44 := by
  rw [← AdjoinRoot.powerBasis_gen p_monic.ne_zero,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic p_monic, AdjoinRoot.powerBasis_dim, p_degree]
  norm_num [p, coeff_zero_eq_eval_zero]

theorem quartic_irreducible : Irreducible (p.comp (X ^ 2)) := by
  apply Polynomial.irreducible_comp p_irreducible
  have : Fact (Irreducible p) := ⟨p_irreducible⟩
  rw [Polynomial.map_pow, map_X]
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro b hb
  have hn : ¬ IsSquare (1 / 44 : ℚ) := by norm_num
  apply hn
  rw [← p_norm, ← hb]
  exact (show IsSquare (b ^ 2) from ⟨b, sq b⟩).map (Algebra.norm ℚ)

theorem p_root : aeval s p = 0 := by
  simp [p]
  linarith only [s_eq]

theorem degrees :
    (minpoly ℚ s).natDegree = 2 ∧ (minpoly ℚ (Real.sqrt s)).natDegree = 4 := by
  have hs : aeval (Real.sqrt s) (p.comp (X ^ 2)) = 0 := by
    rw [aeval_comp, _root_.map_pow, aeval_X, Real.sq_sqrt s_pos.le]
    exact p_root
  have hm := p_monic.comp (monic_X_pow 2) (by simp)
  rw [← minpoly.eq_of_irreducible_of_monic p_irreducible p_root p_monic,
    ← minpoly.eq_of_irreducible_of_monic quartic_irreducible hs hm, natDegree_comp,
    p_degree, natDegree_X_pow]
  decide

/-! ## Sharp certificate on the left and top sides -/

def gap (a b c d : ℝ) := s * (P a b * Q c d) - F a b c d ^ 2

def Ordered (a b c d : ℝ) : Prop := a = -1 ∧ b = U ∧ c = V ∧ d = 1

/-- Nonnegative gap, with equality only at the candidate up to row exchange. -/
def Cap (a b c d : ℝ) : Prop :=
  0 ≤ gap a b c d ∧ (gap a b c d = 0 → Ordered a b c d ∨ Ordered b a d c)

theorem Cap.flip {a b c d : ℝ} (h : Cap a b c d) : Cap b a d c := by
  have he : gap b a d c = gap a b c d := by unfold gap P Q F; ring
  rw [Cap, he]
  exact ⟨h.1, fun h0 => (h.2 h0).symm⟩

def A := 80*s - 30
def line (u : ℝ) := 2*A*u + 40*s - 140
def residual (u v : ℝ) := (10+5*u)*v + 5*(4+u)

theorem A_pos : 0 < A := by unfold A; linarith only [s_bounds.1]

theorem line_U : line U = 0 := by
  unfold line A s U
  linear_combination (16/11) * root_eq

theorem residual_UV : residual U V = 0 := by
  unfold residual U V
  linear_combination -root_eq / 4

/-- A polynomial identity on the entire affine face, with no interval restriction. -/
theorem sharp_identity (u v : ℝ) :
    80*A * gap (-1) u v 1 = Q v 1 * line u ^ 2 + 16*A * residual u v ^ 2 := by
  unfold gap line residual A P F Q
  linear_combination (2000 * (20 + 4*v^2)) * s_eq

theorem left_top (u v : ℝ) : Cap (-1) u v 1 := by
  have hp := A_pos
  have hq := Q_pos v 1
  have he := sharp_identity u v
  constructor
  · exact nonneg_of_mul_nonneg_right (he.symm ▸ (by positivity)) (by positivity : 0 < 80*A)
  intro h0
  rw [h0, mul_zero] at he
  obtain ⟨hl,hr⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).mp he.symm
  have hl' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hl).resolve_left hq.ne')
  have hr' := sq_eq_zero_iff.mp ((mul_eq_zero.mp hr).resolve_left (by positivity))
  have hu : u = U := by
    apply mul_left_cancel₀ hp.ne'
    unfold line at hl'
    have hlU := line_U
    unfold line at hlU
    linarith only [hl', hlU]
  subst u
  have hv : v = V := by
    have hu0 : -1 < U := witness_bounds.1.1
    apply mul_left_cancel₀ (by linarith only [hu0] : (10 + 5 * U) ≠ 0)
    unfold residual at hr'
    have hrV := residual_UV
    unfold residual at hrV
    linarith only [hr', hrV]
  exact Or.inl ⟨rfl, rfl, hv, rfl⟩

theorem witness_pearson : pearson (xs (-1) U) (ys V 1) = Real.sqrt s := by
  have hg : gap (-1) U V 1 = 0 := by
    have h := sharp_identity U V
    rw [line_U, residual_UV] at h
    exact (mul_eq_zero.mp (by simpa using h : 80 * A * gap (-1) U V 1 = 0)).resolve_left
      (mul_pos (by norm_num) A_pos).ne'
  have hp := P_pos (-1) U
  have hq := Q_pos V 1
  have he : pearson (xs (-1) U) (ys V 1) ^ 2 = s := by
    rw [corr_sq, div_eq_iff (mul_pos hp hq).ne']
    exact (sub_eq_zero.mp hg).symm
  have hf : 0 < F (-1) U V 1 := by
    have hu : 0 < U := by unfold U; linarith only [root_bounds.1]
    have hv : V < 0 := by unfold V; linarith only [root_bounds.1]
    unfold F
    nlinarith only [hu, hv, mul_neg_of_pos_of_neg hu hv]
  have hr : 0 < pearson (xs (-1) U) (ys V 1) := by rw [corr]; positivity
  exact (Real.sqrt_sq hr.le).symm.trans (congrArg Real.sqrt he)

theorem witness : Real.sqrt s ∈ values D E := by
  obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := witness_bounds
  exact ⟨_, _, allowed_x.mpr ⟨by norm_num, hu.le, hu'.le⟩,
    allowed_y.mpr ⟨⟨hv.le, hv'.le⟩, by norm_num⟩, witness_pearson.symm⟩

/-! ## Nine strict certificates at the smaller squared threshold 22/25 -/

def slack (a b c d : ℝ) := 22 * P a b * Q c d - 25 * F a b c d ^ 2

theorem strict_cap {a b c d : ℝ} (h : 0 ≤ slack a b c d) : Cap a b c d := by
  have hp := mul_pos (P_pos a b) (Q_pos c d)
  have hk := mul_lt_mul_of_pos_right s_bounds.1 hp
  have hg : 0 < gap a b c d := by
    unfold slack at h
    unfold gap
    linarith only [h, hk]
  exact ⟨hg.le, fun h0 => (hg.ne' h0).elim⟩

/-! ### Parallel sides, including two copies of the same side -/

theorem left_left (c d : ℝ) : Cap (-1) (-1) c d := by
  apply strict_cap
  rw [show slack (-1) (-1) c d =
      303 * (c+d+4 - 260/303)^2 + 880 * (c-d)^2 + 102080/303 by
    unfold slack P Q F; ring]
  positivity

theorem left_right {c d : ℝ} (hc : c ≤ 1) (hd : d ≤ 1) : Cap (-1) 2 c d := by
  apply strict_cap
  have hw := sub_nonneg.mpr hd
  have hv : 0 ≤ 3928 - 1204*(c+2) := by linarith only [hc]
  rw [show slack (-1) 2 c d =
      2092 * (c+2 - 296/523)^2 + 344080/523 +
        (3928 - 1204*(c+2)) * (1-d) + 967 * (1-d)^2 by
    unfold slack P Q F; ring]
  positivity

theorem right_right {c d : ℝ} (hc : c ≤ 1) (hd : d ≤ 1) : Cap 2 2 c d := by
  apply strict_cap
  have hv : 0 ≤ 2-c-d := by linarith only [hc, hd]
  rw [show slack 2 2 c d =
      222 * (2-c-d)^2 + 1870 * (c-d)^2 + 1052 + 1816 * (2-c-d) by
    unfold slack P Q F; ring]
  positivity

theorem bottom_bottom {a b : ℝ} (ha : -1 ≤ a) (hb : -1 ≤ b) : Cap a b (-2) (-2) := by
  apply strict_cap
  have hv : 0 ≤ a+b+2 := by linarith only [ha, hb]
  rw [show slack a b (-2) (-2) =
      365 * (a+b+2)^2 + 1650 * (a-b)^2 + 560 + 1040 * (a+b+2) by
    unfold slack P Q F; ring]
  positivity

theorem bottom_top {a : ℝ} (ha : -1 ≤ a) (b : ℝ) : Cap a b (-2) 1 := by
  apply strict_cap
  have hv : 0 ≤ a+1 := by linarith only [ha]
  rw [show slack a b (-2) 1 =
      1943 * (b+1 + (608*(a+1) - 4301)/1943)^2 +
      (2676960/1943) * (a+1)^2 + (4546080/1943) * (a+1) + 245520/1943 by
    unfold slack P Q F; ring]
  positivity

theorem top_top (a b : ℝ) : Cap a b 1 1 := by
  apply strict_cap
  rw [show slack a b 1 1 =
      392 * (a+b+2 - 223/49)^2 + 1320 * (a-b)^2 + 11220/49 by
    unfold slack P Q F; ring]
  positivity

/-! ### The three remaining perpendicular pairs

Here `u,w` are the distances from the two ends of one side, and `v,z` the
distances along the other. The middle certificate uses nonnegative Bernstein
coefficients. In each of the other two we complete one square. -/

theorem left_bottom {c b : ℝ} (hc : c ∈ Set.Icc (-2) 1) (hb : b ∈ Set.Icc (-1) 2) :
    Cap (-1) b c (-2) := by
  let u := c+2
  let w := 1-c
  let v := b+1
  let z := 2-b
  have hu : 0 ≤ u := by unfold u; linarith only [hc.1]
  have hw : 0 ≤ w := sub_nonneg.mpr hc.2
  have hv : 0 ≤ v := by unfold v; linarith only [hb.1]
  have hz : 0 ≤ z := sub_nonneg.mpr hb.2
  refine strict_cap (nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 81))
  rw [show 81 * slack (-1) b c (-2) =
      (560*(w - 11*u/28)^2 + (66924/7)*u^2) * z^2 +
      (2120*w^2 + 9745*u*w + 9119*u^2) * (2*v*z) +
      (21815*w^2 + 25690*u*w + 22703*u^2) * v^2 by
    unfold slack P Q F u v w z; ring]
  positivity

theorem right_bottom {c b : ℝ} (hc : c ∈ Set.Icc (-2) 1) (hb : b ∈ Set.Icc (-1) 2) :
    Cap 2 b c (-2) := by
  let u := c+2
  let w := 1-c
  let v := b+1
  let z := 2-b
  have hu : 0 ≤ u := by unfold u; linarith only [hc.1]
  have hw : 0 ≤ w := sub_nonneg.mpr hc.2
  have hv : 0 ≤ v := by unfold v; linarith only [hb.1]
  have hz : 0 ≤ z := sub_nonneg.mpr hb.2
  refine strict_cap (nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 81))
  rw [show 81 * slack 2 b c (-2) =
      (21815*w^2 + 14440*u*w + 1328*u^2) * z^2 +
      (11810*w^2 + 17560*u*w + 6272*u^2) * (2*v*z) +
      (19940*w^2 + 26440*u*w + 25328*u^2) * v^2 by
    unfold slack P Q F u v w z; ring]
  positivity

theorem right_top {c b : ℝ} (hc : c ∈ Set.Icc (-2) 1) (hb : b ∈ Set.Icc (-1) 2) :
    Cap 2 b c 1 := by
  let u := c+2
  let w := 1-c
  let v := b+1
  let z := 2-b
  have hu : 0 ≤ u := by unfold u; linarith only [hc.1]
  have hw : 0 ≤ w := sub_nonneg.mpr hc.2
  have hv : 0 ≤ v := by unfold v; linarith only [hb.1]
  have hz : 0 ≤ z := sub_nonneg.mpr hb.2
  refine strict_cap (nonneg_of_mul_nonneg_right ?_ (by norm_num : (0 : ℝ) < 81))
  rw [show 81 * slack 2 b c 1 =
      (22703*z^2 + 30544*v*z + 25328*v^2) * w^2 +
      (13526*z^2 + 14098*v*z + 3776*v^2) * (2*u*w) +
      (13052*(z - 163*v/3263)^2 + (3326400/3263)*v^2) * u^2 by
    unfold slack P Q F u v w z; ring]
  positivity

def Boundary (a c : ℝ) : Prop := a = -1 ∨ a = 2 ∨ c = -2 ∨ c = 1

theorem boundary_cap {a b c d : ℝ} (hx : D.Allows (xs a b)) (hy : E.Allows (ys c d))
    (h1 : Boundary a c) (h2 : Boundary b d) : Cap a b c d := by
  obtain ⟨ha,hb⟩ := allowed_x.mp hx
  obtain ⟨hc,hd⟩ := allowed_y.mp hy
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
  · exact left_left _ _
  · exact left_right hc.2 hd.2
  · exact left_bottom hc hb
  · exact left_top _ _
  · exact (left_right hd.2 hc.2).flip
  · exact right_right hc.2 hd.2
  · exact right_bottom hc hb
  · exact right_top hc hb
  · exact (left_bottom hd ha).flip
  · exact (right_bottom hd ha).flip
  · exact bottom_bottom ha.1 hb.1
  · exact bottom_top ha.1 _
  · exact (left_top _ _).flip
  · exact (right_top hd ha).flip
  · exact (bottom_top hb.1 _).flip
  · exact top_top _ _

/-! ## From the boundary to the full data problem -/

theorem maximum_rows {a b c d : ℝ} (hx : D.Allows (xs a b)) (hy : E.Allows (ys c d))
    (hm : IsGreatest (values D E) (pearson (xs a b) (ys c d))) :
    pearson (xs a b) (ys c d) = Real.sqrt s ∧
    (Ordered a b c d ∨ Ordered b a d c) := by
  have ht := hm.2 witness
  have hs := Real.sqrt_pos.mpr s_pos
  have hp := lt_of_lt_of_le hs ht
  have hdis := (positive_face hx hy hm hp (nonunit a b c d)).1
  have hedge (i : Fin 5) :
      (xs a b i = D.lo i ∨ xs a b i = D.hi i) ∨
      (ys c d i = E.lo i ∨ ys c d i = E.hi i) := by
    by_cases h : (D.lo i : ℝ) < xs a b i ∧ xs a b i < D.hi i
    · exact Or.inr (hy.on_edge _ (fun he => hdis ⟨i,h⟩ ⟨i,he⟩ rfl))
    · exact Or.inl (hx.on_edge _ h)
  have hl : Boundary a c := by simpa [D, E, xs, ys, or_assoc, Boundary] using hedge 3
  have hr : Boundary b d := by simpa [D, E, xs, ys, or_assoc, Boundary] using hedge 4
  have hc := boundary_cap hx hy hl hr
  have hge := pow_le_pow_left₀ hs.le ht 2
  rw [Real.sq_sqrt s_pos.le, corr_sq, le_div_iff₀ (mul_pos (P_pos ..) (Q_pos ..))] at hge
  have he := le_antisymm hc.1 (sub_nonpos.mpr hge)
  refine ⟨(sq_eq_sq₀ hp.le hs.le).mp ?_, hc.2 he.symm⟩
  rw [Real.sq_sqrt s_pos.le, corr_sq, div_eq_iff (mul_pos (P_pos ..) (Q_pos ..)).ne']
  exact (sub_eq_zero.mp he.symm).symm

theorem optimizers {x y : Column} (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) :
    pearson x y = Real.sqrt s ∧
      ((x = xs (-1) U ∧ y = ys V 1) ∨ (x = xs U (-1) ∧ y = ys 1 V)) := by
  obtain ⟨h1,h2⟩ := rows hx hy
  rw [h1,h2] at hm ⊢
  rw [h1] at hx
  rw [h2] at hy
  obtain ⟨he, ho⟩ := maximum_rows hx hy hm
  refine ⟨he, ?_⟩
  rcases ho with ⟨ea, eb, ec, ed⟩ | ⟨eb, ea, ed, ec⟩ <;> simp [ea, eb, ec, ed]

theorem maximum : IsGreatest (values D E) (Real.sqrt s) := by
  obtain ⟨r, hm⟩ := (endpoints D E).2
  obtain ⟨x, y, hx, hy, rfl⟩ := hm.1
  rwa [(optimizers hx hy hm).1] at hm

theorem maximizing_iff {x y : Column} (hx : D.Allows x) (hy : E.Allows y) :
    pearson x y = Real.sqrt s ↔
      (x = xs (-1) U ∧ y = ys V 1) ∨ (x = xs U (-1) ∧ y = ys 1 V) := by
  constructor
  · intro he
    exact (optimizers hx hy (he.symm ▸ maximum)).2
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact witness_pearson
  rw [← witness_pearson, corr, corr]
  congr 1
  · unfold F; ring
  · congr 1
    unfold P Q
    ring

/-! ## The precise field of attainment and sharpness -/

open IntermediateField

theorem s_mem (L : IntermediateField ℚ ℝ) : s ∈ L ↔ Real.sqrt 89 ∈ L := by
  constructor
  · intro h
    rw [show Real.sqrt 89 = 22*s - 10 by unfold s; ring]
    exact sub_mem (mul_mem (ofNat_mem _ _) h) (ofNat_mem _ _)
  · intro h
    exact div_mem (add_mem (ofNat_mem _ _) h) (ofNat_mem _ _)

theorem witness_field (L : IntermediateField ℚ ℝ) :
    (U ∈ L ∧ V ∈ L) ↔ Real.sqrt 89 ∈ L := by
  constructor
  · rintro ⟨hu,_⟩
    rw [show Real.sqrt 89 = 5*U + 3 by unfold U; ring]
    exact add_mem (mul_mem (ofNat_mem _ _) hu) (ofNat_mem _ _)
  · intro h
    exact ⟨div_mem (sub_mem h (ofNat_mem _ _)) (ofNat_mem _ _),
      div_mem (sub_mem (ofNat_mem _ _) h) (ofNat_mem _ _)⟩

theorem same_field : ℚ⟮s⟯ = ℚ⟮Real.sqrt 89⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff, s_mem]
    exact mem_adjoin_simple_self _ _
  · rw [adjoin_simple_le_iff, ← s_mem]
    exact mem_adjoin_simple_self _ _

theorem field_degree : Module.finrank ℚ ℚ⟮Real.sqrt 89⟯ = 2 := by
  have hi : IsIntegral ℚ s := ⟨p, p_monic, p_root⟩
  rw [← same_field, adjoin.finrank hi, degrees.1]

theorem field_iff (L : IntermediateField ℚ ℝ) :
    AttainedIn D E (Real.sqrt s) L ↔ Real.sqrt 89 ∈ L := by
  rw [(common.endpoint (Or.inr maximum)).field_iff L, Real.sq_sqrt s_pos.le, s_mem]

theorem no_rational : ¬ AttainedIn D E (Real.sqrt s) ⊥ := by
  intro h
  have hs := h.square_mem
  rw [Real.sq_sqrt s_pos.le] at hs
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hs
  have hd := degrees.1
  rw [← hq, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hd
  contradiction

/-- The common-box degree bound and both size bounds are simultaneously sharp.
The observed pairs all lie inside the closed rectangle. -/
theorem degree_four :
    Common D E ∧ Fintype.card (Fin 5) = 5 ∧ movableCount D E = 2 ∧
    (∀ i : Fin 5, D.lo i = D.hi i → E.lo i = E.hi i →
      D.lo i ∈ Set.Icc (-1) 2 ∧ E.lo i ∈ Set.Icc (-2) 1) ∧
    0 < Real.sqrt s ∧ IsGreatest (values D E) (Real.sqrt s) ∧
    U ∈ Set.Ioo (-1) 2 ∧ V ∈ Set.Ioo (-2) 1 ∧
    pearson (xs (-1) U) (ys V 1) = Real.sqrt s ∧
    Real.sqrt s ^ 2 = s ∧ (minpoly ℚ s).natDegree = 2 ∧
    (minpoly ℚ (Real.sqrt s)).natDegree = 4 ∧
    Module.finrank ℚ ℚ⟮Real.sqrt 89⟯ = 2 ∧
    (∀ L : IntermediateField ℚ ℝ, AttainedIn D E (Real.sqrt s) L ↔ Real.sqrt 89 ∈ L) ∧
    ¬ AttainedIn D E (Real.sqrt s) ⊥ := by
  exact ⟨common, size.1, size.2, observed_inside, Real.sqrt_pos.mpr s_pos, maximum,
    witness_bounds.1, witness_bounds.2, witness_pearson, Real.sq_sqrt s_pos.le,
    degrees.1, degrees.2, field_degree, field_iff, no_rational⟩

#print axioms maximum
#print axioms maximizing_iff
#print axioms boundary_cap
#print axioms degree_four

end PearsonFive
