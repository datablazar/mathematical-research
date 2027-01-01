import Mathlib

/-!
# A degree-six Pearson maximum with seven records

See README.md for the two box families and the proof map. The main results
are `degree_six` and `degree_six_squares` in namespace `PearsonSeven`.
-/

noncomputable section

namespace PearsonSeven

abbrev Column := Fin 7 → ℝ

def mean (x : Column) : ℝ := (∑ i, x i) / 7

def centered (x y : Column) : ℝ := ∑ i, (x i - mean x) * (y i - mean y)

/-- The ordinary Pearson coefficient, evaluated only on columns with positive scatter. -/
def pearson (x y : Column) : ℝ := centered x y / Real.sqrt (centered x x * centered y y)

/-- The last four records have coordinates
`(u, -1 + m), (v, n), (-h, s), (1 - k, t)`. Setting all offsets to zero gives the segments. -/
def xs (u v h k : ℝ) : Column := ![0, 0, 1, u, v, -h, 1 - k]

def ys (s t m n : ℝ) : Column := ![0, 1, 1, -1 + m, n, s, t]

def S (u v : ℝ) := 2 + u + v
def T (s t : ℝ) := 1 + s + t

def P (u v h k : ℝ) :=
  7 * (1 + u ^ 2 + v ^ 2 + h ^ 2 + (1 - k) ^ 2) - (S u v - h - k) ^ 2

def Q (s t m n : ℝ) :=
  7 * (2 + (-1 + m) ^ 2 + n ^ 2 + s ^ 2 + t ^ 2) - (T s t + m + n) ^ 2

def F (u v s t h k m n : ℝ) :=
  7 * (1 + u * (-1 + m) + v * n - h * s + (1 - k) * t) -
    (S u v - h - k) * (T s t + m + n)

theorem center_eq (x y : Column) :
    7 * centered x y = 7 * (∑ i, x i * y i) - (∑ i, x i) * (∑ i, y i) := by
  have h (i : Fin 7) : (x i - mean x) * (y i - mean y) =
      x i * y i - x i * mean y - mean x * y i + mean x * mean y := by ring
  simp only [centered, h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  simp [mean]
  ring

theorem center_pos (x : Column) (h : x 0 = 0) (k : x 2 = 1) : 0 < centered x x := by
  apply Finset.sum_pos'
  · exact fun i _ => mul_self_nonneg _
  · by_cases hx : mean x = 0
    · exact ⟨2, Finset.mem_univ _, by rw [hx, k]; norm_num⟩
    · exact ⟨0, Finset.mem_univ _, mul_self_pos.mpr (by rw [h, zero_sub]; exact neg_ne_zero.mpr hx)⟩

theorem center_x (u v h k : ℝ) :
    7 * centered (xs u v h k) (xs u v h k) = P u v h k := by
  rw [center_eq]
  simp [xs, P, S, Fin.sum_univ_succ]
  ring

theorem center_y (s t m n : ℝ) :
    7 * centered (ys s t m n) (ys s t m n) = Q s t m n := by
  rw [center_eq]
  simp [ys, Q, T, Fin.sum_univ_succ]
  ring

theorem center_xy (u v s t h k m n : ℝ) :
    7 * centered (xs u v h k) (ys s t m n) = F u v s t h k m n := by
  rw [center_eq]
  simp [xs, ys, F, S, T, Fin.sum_univ_succ]
  ring

theorem P_pos (u v h k : ℝ) : 0 < P u v h k := by
  rw [← center_x]
  exact mul_pos (by norm_num) (center_pos _ rfl rfl)

theorem Q_pos (s t m n : ℝ) : 0 < Q s t m n := by
  rw [← center_y]
  exact mul_pos (by norm_num) (center_pos _ rfl rfl)

theorem pearson_formula (u v s t h k m n : ℝ) :
    pearson (xs u v h k) (ys s t m n) =
    F u v s t h k m n / Real.sqrt (P u v h k * Q s t m n) := by
  unfold pearson
  rw [← center_x, ← center_y, ← center_xy, mul_mul_mul_comm,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 * 7), Real.sqrt_mul_self (by norm_num)]
  rw [mul_div_mul_left _ _ (by norm_num : (7 : ℝ) ≠ 0)]

theorem pearson_sq (u v s t h k m n : ℝ) :
    pearson (xs u v h k) (ys s t m n) ^ 2 =
    F u v s t h k m n ^ 2 / (P u v h k * Q s t m n) := by
  rw [pearson_formula, div_pow,
    Real.sq_sqrt (mul_pos (P_pos u v h k) (Q_pos s t m n)).le]

open Polynomial

/-- The polynomial for the square of the positive endpoint. -/
def f (z : ℝ) : ℝ := 84 * z ^ 3 - 108 * z ^ 2 + 32 * z - 1

/-- The same cubic normalized to be monic over the rationals. -/
def p : ℚ[X] := X ^ 3 - (C (108 / 84) * X ^ 2 - C (32 / 84) * X + C (1 / 84))

theorem p_monic : p.Monic := by
  unfold p
  apply monic_X_pow_sub
  compute_degree!

theorem p_degree : p.natDegree = 3 := by
  unfold p
  compute_degree!

theorem p_irreducible : Irreducible p := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [p_degree]; decide
  intro q h
  simp only [IsRoot.def, p, eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_add] at h
  rw [← q.num_div_den] at h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  field_simp at h
  have he : 84 * q.num ^ 3 - 108 * q.num ^ 2 * (q.den : ℤ) +
      32 * q.num * (q.den : ℤ) ^ 2 - (q.den : ℤ) ^ 3 = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    linarith only [h]
  let m := Int.castRingHom (ZMod 11)
  have he' := congrArg m he
  simp only [map_sub, map_mul, map_add, map_pow, map_ofNat, map_zero] at he'
  have hmod : ∀ a b : ZMod 11,
      84 * a ^ 3 - 108 * a ^ 2 * b + 32 * a * b ^ 2 - b ^ 3 = 0 → a = 0 ∧ b = 0 := by
    decide
  obtain ⟨ha, hb⟩ := hmod _ _ he'
  obtain ⟨x, y, hxy⟩ := q.isCoprime_num_den.map m
  simp [ha, hb] at hxy
  exact (by decide : (0 : ZMod 11) ≠ 1) hxy

theorem p_norm : Algebra.norm ℚ (AdjoinRoot.root p) = 1 / 84 := by
  rw [← AdjoinRoot.powerBasis_gen p_monic.ne_zero,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic p_monic, AdjoinRoot.powerBasis_dim, p_degree]
  norm_num [p, coeff_zero_eq_eval_zero]

theorem sextic_irreducible : Irreducible (p.comp (X ^ 2)) := by
  apply Polynomial.irreducible_comp p_irreducible
  have : Fact (Irreducible p) := ⟨p_irreducible⟩
  rw [Polynomial.map_pow, map_X]
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro b hb
  have hn : ¬ IsSquare (1 / 84 : ℚ) := by norm_num
  apply hn
  rw [← p_norm, ← hb]
  exact (show IsSquare (b ^ 2) from ⟨b, sq b⟩).map (Algebra.norm ℚ)

theorem p_root {z : ℝ} (hz : f z = 0) : aeval z p = 0 := by
  simp [p]
  unfold f at hz
  linarith

theorem degrees {z : ℝ} (hz : f z = 0) (hpos : 0 ≤ z) :
    (minpoly ℚ z).natDegree = 3 ∧ (minpoly ℚ (Real.sqrt z)).natDegree = 6 := by
  have hs : aeval (Real.sqrt z) (p.comp (X ^ 2)) = 0 := by
    rw [aeval_comp, map_pow, aeval_X, Real.sq_sqrt hpos]
    exact p_root hz
  have hm := p_monic.comp (monic_X_pow 2) (by simp)
  rw [← minpoly.eq_of_irreducible_of_monic p_irreducible (p_root hz) p_monic,
    ← minpoly.eq_of_irreducible_of_monic sextic_irreducible hs hm, natDegree_comp,
    p_degree, natDegree_X_pow]
  decide

/-! ## Two sum-of-squares certificates for the unrestricted face -/

def W (u v : ℝ) := 4 - 6 * u - v
def N (u v : ℝ) := 12 + 8 * u ^ 2 + v ^ 2 - 12 * u - 4 * v + 4 * u * v

def A (u v s : ℝ) := W u v * (5 * s - 1) + 14 * (1 + u + v)
def B (u v t : ℝ) := W u v * (5 * t - 1) - 14 * (4 - u - v)
def D (u v s t : ℝ) := (1 + u + v) * (5 * t - 1) + (4 - u - v) * (5 * s - 1)

/-- Equality in the regression bound is exactly zero residual on the final two rows. -/
theorem regression_gap (u v s t : ℝ) :
    125 * (N u v * Q s t 0 0 - 2 * F u v s t 0 0 0 0 ^ 2) =
      5 * A u v s ^ 2 + 5 * B u v t ^ 2 + (A u v s - B u v t) ^ 2 +
        14 * D u v s t ^ 2 := by
  unfold N Q F A B D W S T
  ring

theorem regression_bound (u v s t : ℝ) :
    2 * F u v s t 0 0 0 0 ^ 2 ≤ N u v * Q s t 0 0 := by
  have hn : 0 ≤ 125 * (N u v * Q s t 0 0 - 2 * F u v s t 0 0 0 0 ^ 2) := by
    rw [regression_gap]
    positivity
  linarith only [hn]

theorem regression_eq_iff (u v s t : ℝ) :
    2 * F u v s t 0 0 0 0 ^ 2 = N u v * Q s t 0 0 ↔ A u v s = 0 ∧ B u v t = 0 := by
  have hg := regression_gap u v s t
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hg
    have ha := sq_nonneg (A u v s)
    have hb := sq_nonneg (B u v t)
    have hc := sq_nonneg (A u v s - B u v t)
    have hd := sq_nonneg (D u v s t)
    constructor <;> apply sq_eq_zero_iff.mp <;> linarith only [hg, ha, hb, hc, hd]
  · rintro ⟨ha, hb⟩
    have hd : 14 * D u v s t = A u v s * (5 * t - 1) - B u v t * (5 * s - 1) := by
      unfold D A B
      ring
    rw [ha, hb] at hd
    have hzero : D u v s t = 0 := by linarith only [hd]
    rw [ha, hb, hzero] at hg
    linarith only [hg]

def a (z : ℝ) := 4 * (35 * z ^ 2 - 29 * z + 1)
def b (z : ℝ) := 2 * (28 * z ^ 2 - 36 * z + 1)
def c (z : ℝ) := 4 * (z - 1) * (14 * z - 1)
def d (z : ℝ) := 12 * z - 8
def e (z : ℝ) := -2 * z - 2

def U (z : ℝ) := b z / a z
def V (z : ℝ) := c z / a z
def Y (z : ℝ) := (1 - z) * (24 * z - 1) / (z * (6 * z + 1))
def Z (z : ℝ) := (46 * z ^ 2 - 33 * z + 1) / (z * (6 * z + 1))

/-- Completion of two squares, with a cubic remainder. -/
theorem cubic_gap (z u v : ℝ) :
    a z ^ 2 * d z * (2 * z * P u v 0 0 - N u v) =
      (d z * (a z * u - b z) + e z * (a z * v - c z)) ^ 2 +
      a z * (a z * v - c z) ^ 2 + 28 * f z * a z * d z := by
  unfold P S N a b c d e f
  ring

theorem cubic_bound {z : ℝ} (hz : f z = 0) (ha : 0 < a z) (hd : 0 < d z) (u v : ℝ) :
    N u v ≤ 2 * z * P u v 0 0 := by
  have hn : 0 ≤ a z ^ 2 * d z * (2 * z * P u v 0 0 - N u v) := by
    rw [cubic_gap, hz]
    positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn (by positivity))

theorem cubic_eq_iff {z : ℝ} (hz : f z = 0) (ha : 0 < a z) (hd : 0 < d z) (u v : ℝ) :
    N u v = 2 * z * P u v 0 0 ↔ u = U z ∧ v = V z := by
  have hg := cubic_gap z u v
  rw [hz] at hg
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at hg
    have hn := sq_nonneg (d z * (a z * u - b z) + e z * (a z * v - c z))
    have hv : a z * v - c z = 0 := by
      by_contra h
      have hp := mul_pos ha (sq_pos_of_ne_zero h)
      linarith only [hg, hn, hp]
    rw [hv, mul_zero, add_zero] at hg
    have hu : a z * u - b z = 0 := by
      by_contra h
      have hp := sq_pos_of_ne_zero (mul_ne_zero hd.ne' h)
      linarith only [hg, hp]
    exact ⟨(eq_div_iff ha.ne').mpr (by linarith only [hu]),
      (eq_div_iff ha.ne').mpr (by linarith only [hv])⟩
  · rintro ⟨rfl, rfl⟩
    have hu : a z * U z - b z = 0 := by unfold U; field_simp; ring
    have hv : a z * V z - c z = 0 := by unfold V; field_simp; ring
    rw [hu, hv] at hg
    have hzero : a z ^ 2 * d z * (2 * z * P (U z) (V z) 0 0 - N (U z) (V z)) = 0 := by
      linarith only [hg]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by positivity))).symm

theorem witness_W {z : ℝ} (ha : 0 < a z) :
    W (U z) (V z) = 28 * z * (6 * z + 1) / a z := by
  unfold W U V
  field_simp
  unfold a b c
  ring

theorem witness_residuals {z : ℝ} (hp : 0 < z) (ha : 0 < a z) :
    A (U z) (V z) (Y z) = 0 ∧ B (U z) (V z) (Z z) = 0 := by
  unfold A B
  rw [witness_W ha]
  unfold U V Y Z
  constructor <;> field_simp <;> unfold a b c <;> ring

theorem edge_bound {z : ℝ} (hz : f z = 0) (ha : 0 < a z) (hd : 0 < d z)
    (u v s t : ℝ) : F u v s t 0 0 0 0 ^ 2 ≤ z * (P u v 0 0 * Q s t 0 0) := by
  have h1 := regression_bound u v s t
  have h2 := mul_le_mul_of_nonneg_right (cubic_bound hz ha hd u v) (Q_pos s t 0 0).le
  linarith only [h1, h2]

theorem edge_attains {z : ℝ} (hz : f z = 0) (ha : 0 < a z) (hd : 0 < d z) (hp : 0 < z) :
    F (U z) (V z) (Y z) (Z z) 0 0 0 0 ^ 2 =
      z * (P (U z) (V z) 0 0 * Q (Y z) (Z z) 0 0) := by
  have h1 := (regression_eq_iff _ _ _ _).mpr (witness_residuals hp ha)
  rw [(cubic_eq_iff hz ha hd _ _).mpr ⟨rfl, rfl⟩] at h1
  linarith only [h1]

/-! ## Root selection and feasibility -/

def Cut (z : ℝ) : Prop := 85777924 / 100000000 < z ∧ z < 85777925 / 100000000

theorem root_exists : ∃ z : ℝ, Cut z ∧ f z = 0 := by
  have hc : Continuous f := by unfold f; fun_prop
  exact intermediate_value_Ioo
    (by norm_num : (85777924 / 100000000 : ℝ) ≤ 85777925 / 100000000)
    hc.continuousOn (show 0 ∈ Set.Ioo (f _) (f _) from ⟨by norm_num [f], by norm_num [f]⟩)

theorem largest_root {z : ℝ} (h : Cut z) (hz : f z = 0) :
    IsGreatest {r : ℝ | f r = 0} z := by
  refine ⟨hz, ?_⟩
  intro r hr
  change f r = 0 at hr
  by_contra! hzr
  have hz' : 0 < z - 17 / 20 := by linarith only [h.1]
  have hr' : 0 < r - 17 / 20 := by linarith only [hz', hzr]
  have hp : 0 < 84 * (r ^ 2 + r * z + z ^ 2) - 108 * (r + z) + 32 := by
    linarith only [hz', hr', mul_pos hr' hz', sq_nonneg (z - 17 / 20), sq_nonneg (r - 17 / 20)]
  have hi := mul_pos (sub_pos.mpr hzr) hp
  unfold f at hr hz
  linarith only [hr, hz, hi]

theorem Cut.pos {z : ℝ} (h : Cut z) : 0 < z := by linarith only [h.1]
theorem Cut.lt {z : ℝ} (h : Cut z) : z < 86 / 100 := by linarith only [h.2]
theorem Cut.d_pos {z : ℝ} (h : Cut z) : 0 < d z := by unfold d; linarith only [h.1]

theorem Cut.a_pos {z : ℝ} (h : Cut z) : 0 < a z := by
  unfold a
  linarith only [h.1, sq_nonneg (z - 17 / 20)]

/-- The four closed edges in the small square version. -/
structure Edges (u v s t : ℝ) : Prop where
  ulo : -2472 / 1000 ≤ u
  uhi : u ≤ -2471 / 1000
  vlo : -835 / 1000 ≤ v
  vhi : v ≤ -834 / 1000
  slo : 528 / 1000 ≤ s
  shi : s ≤ 529 / 1000
  tlo : 1240 / 1000 ≤ t
  thi : t ≤ 1241 / 1000

def EdgeInterior (u v s t : ℝ) : Prop :=
  u ∈ Set.Ioo (-2472 / 1000) (-2471 / 1000) ∧
  v ∈ Set.Ioo (-835 / 1000) (-834 / 1000) ∧
  s ∈ Set.Ioo (528 / 1000) (529 / 1000) ∧
  t ∈ Set.Ioo (1240 / 1000) (1241 / 1000)

theorem EdgeInterior.closed {u v s t : ℝ} (g : EdgeInterior u v s t) : Edges u v s t := by
  rcases g with ⟨⟨ul, uh⟩, ⟨vl, vh⟩, ⟨sl, sh⟩, ⟨tl, th⟩⟩
  exact ⟨ul.le, uh.le, vl.le, vh.le, sl.le, sh.le, tl.le, th.le⟩

theorem witness_bounds {z : ℝ} (h : Cut z) : EdgeInterior (U z) (V z) (Y z) (Z z) := by
  have hp := h.pos
  have ha := h.a_pos
  have hw : 0 < z * (6 * z + 1) := by positivity
  have hlo := pow_lt_pow_left₀ h.1 (by norm_num) (by decide : (2 : ℕ) ≠ 0)
  have hhi := pow_lt_pow_left₀ h.2 hp.le (by decide : (2 : ℕ) ≠ 0)
  simp only [EdgeInterior, Set.mem_Ioo, U, V, Y, Z, lt_div_iff₀ ha, div_lt_iff₀ ha,
    lt_div_iff₀ hw, div_lt_iff₀ hw]
  unfold a b c
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals linarith only [h.1, h.2, hlo, hhi]

/-! ## The four disjoint squares

The following estimates compare each point with its projection onto the four edges
by exact finite differences. The constants have deliberately been rounded outwards.
-/

structure Offsets (h k m n : ℝ) : Prop where
  hlo : 0 ≤ h
  hhi : h ≤ 1 / 1000
  klo : 0 ≤ k
  khi : k ≤ 1 / 1000
  mlo : 0 ≤ m
  mhi : m ≤ 1 / 1000
  nlo : 0 ≤ n
  nhi : n ≤ 1 / 1000

theorem offsets_zero : Offsets 0 0 0 0 := by constructor <;> norm_num

section Square
variable {u v s t h k m n : ℝ}

theorem Edges.P_upper (g : Edges u v s t) : P u v 0 0 ≤ 65 := by
  have hu : u ^ 2 ≤ (2472 / 1000 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [g.ulo]) (by linarith only [g.uhi])
  have hv : v ^ 2 ≤ (835 / 1000 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [g.vlo]) (by linarith only [g.vhi])
  unfold P
  linarith only [hu, hv, sq_nonneg (S u v)]

theorem Edges.Q_upper (g : Edges u v s t) (o : Offsets h k m n) : Q s t m n ≤ 27 := by
  have hm : (-1 + m) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    sq_le_sq' (by linarith only [o.mlo]) (by linarith only [o.mhi])
  have hn := pow_le_pow_left₀ o.nlo o.nhi 2
  have hs := pow_le_pow_left₀ (by linarith only [g.slo]) g.shi 2
  have ht := pow_le_pow_left₀ (by linarith only [g.tlo]) g.thi 2
  have hy : 276 / 100 ≤ T s t + m + n := by
    unfold T
    linarith only [g.slo, g.tlo, o.mlo, o.nlo]
  have hy2 := pow_le_pow_left₀ (by norm_num) hy 2
  unfold Q
  linarith only [hm, hn, hs, ht, hy2]

theorem Edges.F_lower (g : Edges u v s t) (o : Offsets h k m n) :
    36 ≤ F u v s t h k m n := by
  have hu : 247 / 100 * (999 / 1000) ≤ -u * (1 - m) := by
    apply mul_le_mul <;> linarith only [g.uhi, o.mhi]
  have hv : -v * n ≤ 835 / 1000 * (1 / 1000) := by
    apply mul_le_mul <;> linarith only [g.vlo, o.nlo, o.nhi]
  have hs : h * s ≤ 1 / 1000 * (529 / 1000) := by
    apply mul_le_mul <;> linarith only [o.hhi, g.slo, g.shi]
  have ht : 999 / 1000 * (1240 / 1000) ≤ (1 - k) * t := by
    apply mul_le_mul <;> linarith only [o.khi, g.tlo]
  have hxy : 130 / 100 * (276 / 100) ≤
      (-S u v + h + k) * (T s t + m + n) := by
    unfold S T
    apply mul_le_mul <;> linarith only [g.uhi, g.vhi, g.slo, g.tlo, o.hlo, o.klo, o.mlo, o.nlo]
  unfold F
  linarith only [hu, hv, hs, ht, hxy]

theorem Edges.P_drop (g : Edges u v s t) (o : Offsets h k m n) :
    P u v 0 0 - P u v h k ≤ (262 * h + 1662 * k) / 100 := by
  have he : -131 / 100 ≤ S u v := by unfold S; linarith only [g.ulo, g.vlo]
  have hh := mul_le_mul_of_nonneg_right he o.hlo
  have hk := mul_le_mul_of_nonneg_right he o.klo
  unfold P
  linarith only [hh, hk, sq_nonneg h, sq_nonneg k, sq_nonneg (h - k)]

theorem Edges.Q_drop (g : Edges u v s t) (o : Offsets h k m n) :
    Q s t 0 0 - Q s t m n ≤ (1954 * m + 554 * n) / 100 := by
  have he : T s t ≤ 277 / 100 := by unfold T; linarith only [g.shi, g.thi]
  have hm := mul_le_mul_of_nonneg_right he o.mlo
  have hn := mul_le_mul_of_nonneg_right he o.nlo
  unfold Q
  linarith only [hm, hn, sq_nonneg m, sq_nonneg n, sq_nonneg (m - n)]

theorem Edges.F_drop (g : Edges u v s t) (o : Offsets h k m n) :
    (92 * h + 590 * k + 1590 * m + 450 * n) / 100 ≤
      F u v s t 0 0 0 0 - F u v s t h k m n := by
  have hh : 92 / 100 ≤ 7 * s - T s t - m - n := by
    unfold T
    linarith only [g.slo, g.thi, o.mhi, o.nhi]
  have hk : 590 / 100 ≤ 7 * t - T s t - m - n := by
    unfold T
    linarith only [g.shi, g.tlo, o.mhi, o.nhi]
  have hm : 1590 / 100 ≤ S u v - 7 * u := by unfold S; linarith only [g.uhi, g.vlo]
  have hn : 450 / 100 ≤ S u v - 7 * v := by unfold S; linarith only [g.ulo, g.vhi]
  unfold F
  linarith only [mul_le_mul_of_nonneg_right hh o.hlo, mul_le_mul_of_nonneg_right hk o.klo,
    mul_le_mul_of_nonneg_right hm o.mlo, mul_le_mul_of_nonneg_right hn o.nlo]

theorem Edges.product_drop (g : Edges u v s t) (o : Offsets h k m n) :
    P u v 0 0 * Q s t 0 0 - P u v h k * Q s t m n ≤
      (262 * h + 1662 * k) / 100 * 27 + (1954 * m + 554 * n) / 100 * 65 := by
  have hp := mul_le_mul (g.P_drop o) (g.Q_upper o) (Q_pos s t m n).le
    (by linarith only [o.hlo, o.klo])
  have hq := mul_le_mul (g.Q_drop o) g.P_upper (P_pos u v 0 0).le
    (by linarith only [o.mlo, o.nlo])
  linarith only [hp, hq]

/-- A quantitative loss in the squared-correlation certificate for moving off the edges. -/
theorem strict_interior_loss {z : ℝ} (hz : Cut z) (g : Edges u v s t) (o : Offsets h k m n) :
    z * (P u v 0 0 * Q s t 0 0) - F u v s t 0 0 0 0 ^ 2 + (h + k + m + n) ≤
      z * (P u v h k * Q s t m n) - F u v s t h k m n ^ 2 := by
  have hpq := mul_le_mul (g.product_drop o) hz.lt.le hz.pos.le
    (by linarith only [o.hlo, o.klo, o.mlo, o.nlo])
  have hf : 72 ≤ F u v s t 0 0 0 0 + F u v s t h k m n := by
    linarith only [g.F_lower offsets_zero, g.F_lower o]
  have hf2 := mul_le_mul (g.F_drop o) hf (by norm_num)
    (by linarith only [g.F_drop o, o.hlo, o.klo, o.mlo, o.nlo])
  linarith only [hpq, hf2, o.hlo, o.klo, o.mlo, o.nlo]

end Square

/-! ## Endpoint and uniqueness -/

section Endpoint
variable {z : ℝ}

theorem equality_face (h : Cut z) (hz : f z = 0) (u v s t : ℝ)
    (he : F u v s t 0 0 0 0 ^ 2 = z * (P u v 0 0 * Q s t 0 0)) :
    u = U z ∧ v = V z ∧ s = Y z ∧ t = Z z := by
  have h1 := regression_bound u v s t
  have h2 := mul_le_mul_of_nonneg_right (cubic_bound hz h.a_pos h.d_pos u v) (Q_pos s t 0 0).le
  have h3 : N u v = 2 * z * P u v 0 0 := by
    apply mul_right_cancel₀ (Q_pos s t 0 0).ne'
    linarith only [he, h1, h2]
  obtain ⟨rfl, rfl⟩ := (cubic_eq_iff hz h.a_pos h.d_pos u v).mp h3
  have h4 := (regression_eq_iff (U z) (V z) s t).mp (by linarith only [he, h1, h2])
  have hw : 0 < W (U z) (V z) := by
    rw [witness_W h.a_pos]
    have hp := h.pos
    have ha := h.a_pos
    positivity
  obtain ⟨ha, hb⟩ := witness_residuals h.pos h.a_pos
  obtain ⟨hs, ht⟩ := h4
  unfold A at hs ha
  unfold B at ht hb
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> apply mul_left_cancel₀ hw.ne' <;> linarith only [hs, ht, ha, hb]

theorem witness_pearson (h : Cut z) (hz : f z = 0) :
    pearson (xs (U z) (V z) 0 0) (ys (Y z) (Z z) 0 0) = Real.sqrt z := by
  have hg := (witness_bounds h).closed
  have hf := hg.F_lower offsets_zero
  symm
  apply (Real.sqrt_eq_iff_eq_sq h.pos.le _).mpr
  · rw [pearson_sq]
    exact (eq_div_iff (mul_pos (P_pos ..) (Q_pos ..)).ne').mpr
      (edge_attains hz h.a_pos h.d_pos h.pos).symm
  · rw [pearson_formula]
    exact div_nonneg (by linarith only [hf]) (Real.sqrt_nonneg _)

theorem edge_maximum (h : Cut z) (hz : f z = 0) (u v s t : ℝ) :
    pearson (xs u v 0 0) (ys s t 0 0) ≤ Real.sqrt z ∧
    (pearson (xs u v 0 0) (ys s t 0 0) = Real.sqrt z ↔
      u = U z ∧ v = V z ∧ s = Y z ∧ t = Z z) := by
  have hp := mul_pos (P_pos u v 0 0) (Q_pos s t 0 0)
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [pearson_sq]
    exact (div_le_iff₀ hp).mpr (edge_bound hz h.a_pos h.d_pos u v s t)
  · constructor
    · intro he
      have he2 := congrArg (fun x : ℝ => x ^ 2) he
      rw [pearson_sq, Real.sq_sqrt h.pos.le] at he2
      exact equality_face h hz u v s t ((div_eq_iff hp.ne').mp he2)
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact witness_pearson h hz

theorem squares_maximum (h : Cut z) (hz : f z = 0) {u v s t i j m n : ℝ}
    (g : Edges u v s t) (o : Offsets i j m n) :
    pearson (xs u v i j) (ys s t m n) ≤ Real.sqrt z ∧
    (pearson (xs u v i j) (ys s t m n) = Real.sqrt z ↔
      u = U z ∧ v = V z ∧ s = Y z ∧ t = Z z ∧ i = 0 ∧ j = 0 ∧ m = 0 ∧ n = 0) := by
  have hp := mul_pos (P_pos u v i j) (Q_pos s t m n)
  have h1 := edge_bound hz h.a_pos h.d_pos u v s t
  have h2 := strict_interior_loss h g o
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [pearson_sq, div_le_iff₀ hp]
    linarith only [h1, h2, o.hlo, o.klo, o.mlo, o.nlo]
  · constructor
    · intro he
      have he2 := congrArg (fun x : ℝ => x ^ 2) he
      rw [pearson_sq, Real.sq_sqrt h.pos.le, div_eq_iff hp.ne'] at he2
      have ho : i = 0 ∧ j = 0 ∧ m = 0 ∧ n = 0 := by
        repeat' constructor
        all_goals linarith only [h1, h2, he2, o.hlo, o.klo, o.mlo, o.nlo]
      rcases ho with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨hu, hv, hs, ht⟩ := (edge_maximum h hz u v s t).2.mp he
      exact ⟨hu, hv, hs, ht, rfl, rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact witness_pearson h hz

open IntermediateField

/-- The four coordinates together generate the cubic field, with no surplus extension. -/
theorem witness_field (h : Cut z) (hz : f z = 0) :
    Module.finrank ℚ ℚ⟮z⟯ = 3 ∧
    ∀ K : IntermediateField ℚ ℝ,
      (U z ∈ K ∧ V z ∈ K ∧ Y z ∈ K ∧ Z z ∈ K) ↔ z ∈ K := by
  have hi : IsIntegral ℚ z := ⟨p, p_monic, p_root hz⟩
  refine ⟨(adjoin.finrank hi).trans (degrees hz h.pos.le).1, ?_⟩
  intro K
  constructor
  · rintro ⟨hu, hv, hs, ht⟩
    have he : z = F (U z) (V z) (Y z) (Z z) 0 0 0 0 ^ 2 /
        (P (U z) (V z) 0 0 * Q (Y z) (Z z) 0 0) :=
      (eq_div_iff (mul_pos (P_pos ..) (Q_pos ..)).ne').mpr
        (edge_attains hz h.a_pos h.d_pos h.pos).symm
    rw [he]
    unfold F P Q S T
    repeat' first | assumption | apply div_mem | apply mul_mem | apply sub_mem | apply add_mem
                  | apply neg_mem | apply zero_mem | apply one_mem | apply ofNat_mem
  · intro hk
    unfold U V Y Z a b c
    repeat' first | assumption | constructor | apply div_mem | apply mul_mem | apply sub_mem
                  | apply add_mem | apply one_mem | apply ofNat_mem

end Endpoint

/-! ## The two products of rectangles, expressed directly in the observed coordinates -/

abbrev Point := ℝ × ℝ

/-- The first three records are (0,0), (0,1), (1,1). Choose one independent pair
from each of the four indicated sets. -/
def values (boxes : Fin 4 → Set Point) : Set ℝ :=
  {r | ∃ a b c d : Point,
    a ∈ boxes 0 ∧ b ∈ boxes 1 ∧ c ∈ boxes 2 ∧ d ∈ boxes 3 ∧
    r = pearson ![0, 0, 1, a.1, b.1, c.1, d.1] ![0, 1, 1, a.2, b.2, c.2, d.2]}

def segments : Fin 4 → Set Point :=
  ![Set.Icc (-3) 3 ×ˢ {-1}, Set.Icc (-3) 3 ×ˢ {0},
    {0} ×ˢ Set.Icc (-3) 3, {1} ×ˢ Set.Icc (-3) 3]

def smallSquare (l b : ℝ) : Set Point :=
  Set.Icc (l / 1000) ((l + 1) / 1000) ×ˢ Set.Icc (b / 1000) ((b + 1) / 1000)

def squares : Fin 4 → Set Point :=
  ![smallSquare (-2472) (-1000), smallSquare (-835) 0,
    smallSquare (-1) 528, smallSquare 999 1240]

open MeasureTheory in
theorem area (l b : ℝ) :
    volume (smallSquare l b) = ENNReal.ofReal (1 / 1000000) := by
  rw [smallSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

open MeasureTheory in
theorem squares_positive (i : Fin 4) : 0 < volume (squares i) := by
  fin_cases i <;> simp [squares, area]

theorem squares_disjoint : Pairwise (fun i j : Fin 4 => Disjoint (squares i) (squares j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro ⟨x,y⟩ hi hj
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  all_goals norm_num [squares, smallSquare] at hi hj
  all_goals linarith

theorem segment_values (r : ℝ) :
    r ∈ values segments ↔
      ∃ u v s t : ℝ, u ∈ Set.Icc (-3) 3 ∧ v ∈ Set.Icc (-3) 3 ∧
        s ∈ Set.Icc (-3) 3 ∧ t ∈ Set.Icc (-3) 3 ∧ r = pearson (xs u v 0 0) (ys s t 0 0) := by
  constructor
  · rintro ⟨⟨u,p⟩, ⟨v,q⟩, ⟨x,s⟩, ⟨y,t⟩, ha, hb, hc, hd, rfl⟩
    simp [segments] at ha hb hc hd
    rcases ha with ⟨hu, rfl⟩
    rcases hb with ⟨hv, rfl⟩
    rcases hc with ⟨rfl, hs⟩
    rcases hd with ⟨rfl, ht⟩
    exact ⟨u, v, s, t, hu, hv, hs, ht, by simp [xs, ys]⟩
  · rintro ⟨u, v, s, t, hu, hv, hs, ht, rfl⟩
    refine ⟨(u,-1), (v,0), (0,s), (1,t), ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [segments, xs, ys, hu, hv, hs, ht]

theorem square_values (r : ℝ) :
    r ∈ values squares ↔ ∃ u v s t h k m n : ℝ,
      Edges u v s t ∧ Offsets h k m n ∧ r = pearson (xs u v h k) (ys s t m n) := by
  constructor
  · rintro ⟨⟨u,p⟩, ⟨v,q⟩, ⟨x,s⟩, ⟨y,t⟩, ha, hb, hc, hd, rfl⟩
    norm_num [squares, smallSquare] at ha hb hc hd
    refine ⟨u, v, s, t, -x, 1 - y, p + 1, q, ?_, ?_, ?_⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · simp [xs, ys]
  · rintro ⟨u, v, s, t, h, k, m, n, g, o, rfl⟩
    refine ⟨(u,-1+m), (v,n), (-h,s), (1-k,t), ?_, ?_, ?_, ?_, rfl⟩
    all_goals
      rcases g with ⟨ul, uh, vl, vh, sl, sh, tl, th⟩
      rcases o with ⟨hl, hh, kl, kh, ml, mh, nl, nh⟩
      norm_num [squares, smallSquare]
      repeat' apply And.intro
      all_goals linarith

theorem segments_greatest {z : ℝ} (h : Cut z) (hz : f z = 0) :
    IsGreatest (values segments) (Real.sqrt z) := by
  constructor
  · apply (segment_values _).mpr
    refine ⟨U z, V z, Y z, Z z, ?_, ?_, ?_, ?_, (witness_pearson h hz).symm⟩
    all_goals
      rcases (witness_bounds h).closed with ⟨ul, uh, vl, vh, sl, sh, tl, th⟩
      exact ⟨by linarith, by linarith⟩
  · intro r hr
    obtain ⟨u, v, s, t, _, _, _, _, rfl⟩ := (segment_values r).mp hr
    exact (edge_maximum h hz u v s t).1

theorem squares_greatest {z : ℝ} (h : Cut z) (hz : f z = 0) :
    IsGreatest (values squares) (Real.sqrt z) := by
  constructor
  · exact (square_values _).mpr ⟨U z, V z, Y z, Z z, 0, 0, 0, 0,
      (witness_bounds h).closed, offsets_zero, (witness_pearson h hz).symm⟩
  · intro r hr
    obtain ⟨u, v, s, t, i, j, m, n, g, o, rfl⟩ := (square_values r).mp hr
    exact (squares_maximum h hz g o).1

/-- The positive attainable maximum for the four segments has degree six,
and its square has degree three. There are no numerical hypotheses. -/
theorem degree_six :
    ∃ z : ℝ, Cut z ∧ IsGreatest {r : ℝ | f r = 0} z ∧ 0 < Real.sqrt z ∧
      IsGreatest (values segments) (Real.sqrt z) ∧
      (minpoly ℚ z).natDegree = 3 ∧ (minpoly ℚ (Real.sqrt z)).natDegree = 6 := by
  obtain ⟨z, h, hz⟩ := root_exists
  exact ⟨z, h, largest_root h hz, Real.sqrt_pos.mpr h.pos,
    segments_greatest h hz, degrees hz h.pos.le⟩

open IntermediateField MeasureTheory in
/-- The same exact maximum holds for four pairwise disjoint squares of positive area.
The same attaining coordinates generate precisely the cubic field. -/
theorem degree_six_squares :
    Pairwise (fun i j : Fin 4 => Disjoint (squares i) (squares j)) ∧
    (∀ i : Fin 4, 0 < volume (squares i)) ∧
    ∃ z : ℝ, Cut z ∧ IsGreatest {r : ℝ | f r = 0} z ∧ 0 < Real.sqrt z ∧
      IsGreatest (values segments) (Real.sqrt z) ∧
      IsGreatest (values squares) (Real.sqrt z) ∧
      (minpoly ℚ z).natDegree = 3 ∧ (minpoly ℚ (Real.sqrt z)).natDegree = 6 ∧
      EdgeInterior (U z) (V z) (Y z) (Z z) ∧
      pearson (xs (U z) (V z) 0 0) (ys (Y z) (Z z) 0 0) = Real.sqrt z ∧
      Module.finrank ℚ ℚ⟮z⟯ = 3 ∧
      ∀ K : IntermediateField ℚ ℝ,
        (U z ∈ K ∧ V z ∈ K ∧ Y z ∈ K ∧ Z z ∈ K) ↔ z ∈ K := by
  obtain ⟨z, h, hz⟩ := root_exists
  obtain ⟨d3, d6⟩ := degrees hz h.pos.le
  exact ⟨squares_disjoint, squares_positive, z, h, largest_root h hz, Real.sqrt_pos.mpr h.pos,
    segments_greatest h hz, squares_greatest h hz, d3, d6, witness_bounds h,
    witness_pearson h hz, witness_field h hz⟩

#print axioms edge_maximum
#print axioms squares_maximum
#print axioms degree_six
#print axioms degree_six_squares

end PearsonSeven
