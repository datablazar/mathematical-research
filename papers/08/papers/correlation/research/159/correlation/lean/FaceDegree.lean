import Mathlib

/-!
# Degree bounds for Pearson correlation on independently varying rational rectangles

The input is one `Intervals` object per column. Every coordinate is a closed rational
interval, and fixed entries use singletons. Each column must have two fixed unequal
entries. The main theorem is `PearsonFace.individual_rectangles` at the end of the file.
`EndpointFacts` specifies the conclusions and `pearson_eq` gives the ordinary centered
formula. See README.md for the proof map and the separate sharpness examples.
-/

noncomputable section

namespace PearsonFace

open Matrix Polynomial

/-- The integrality clause excludes the spurious degree zero of a transcendental element. -/
def DegreeAtMost (x : ℝ) (d : ℕ) : Prop :=
  IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree ≤ d

theorem DegreeAtMost.mono {x : ℝ} {d e : ℕ} (h : DegreeAtMost x d) (he : d ≤ e) :
    DegreeAtMost x e := ⟨h.1, h.2.trans he⟩

theorem DegreeAtMost.of_square {x : ℝ} {d : ℕ} (h : DegreeAtMost (x ^ 2) d) :
    DegreeAtMost x (2 * d) := by
  let p := minpoly ℚ (x ^ 2)
  have hm : (p.comp (X ^ 2)).Monic :=
    (minpoly.monic h.1).comp (monic_X_pow 2) (by simp)
  have ha : aeval x (p.comp (X ^ 2)) = 0 := by
    rw [aeval_comp, _root_.map_pow, aeval_X]
    exact minpoly.aeval ℚ (x ^ 2)
  refine ⟨⟨_, hm, ha⟩, (natDegree_le_of_dvd (minpoly.dvd ℚ x ha) hm.ne_zero).trans ?_⟩
  rw [natDegree_comp, natDegree_X_pow, mul_comm]
  exact Nat.mul_le_mul_left _ h.2

def realify {I J : Type} (A : Matrix I J ℚ) : Matrix I J ℝ :=
  A.map (algebraMap ℚ ℝ)

theorem realify_mul {I J K : Type} [Fintype J] (A : Matrix I J ℚ) (B : Matrix J K ℚ) :
    realify (A * B) = realify A * realify B := Matrix.map_mul

/-- The nonzero eigenvalues of a rational matrix have degree bounded by its rank.
The nullspace counts at most the multiplicity of zero. Strip off that entire power. -/
theorem eigen_degree {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℚ)
    {μ : ℝ} (hμ : μ ≠ 0) {w : I → ℝ} (hw : w ≠ 0)
    (he : realify M *ᵥ w = μ • w) : DegreeAtMost μ M.rank := by
  have hev : Module.End.HasEigenvector (realify M).mulVecLin μ w :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he, hw⟩
  have hr := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
    (Module.End.hasEigenvalue_of_hasEigenvector hev)
  rw [Matrix.charpoly_mulVecLin, realify, Matrix.charpoly_map, IsRoot.def,
    eval_map_algebraMap] at hr
  refine ⟨⟨M.charpoly, M.charpoly_monic, hr⟩, ?_⟩
  have hgeo := LinearMap.finrank_eigenspace_le M.mulVecLin 0
  rw [Module.End.eigenspace_zero, Matrix.charpoly_mulVecLin] at hgeo
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hdim
  have hd := pow_rootMultiplicity_dvd M.charpoly 0
  rw [C_0, sub_zero] at hd
  obtain ⟨q, hq⟩ := hd
  have hne : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact M.charpoly_monic.ne_zero hq
  rw [hq, _root_.map_mul, _root_.map_pow, aeval_X] at hr
  have hrq := (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hμ)
  have hp := natDegree_le_of_dvd (minpoly.dvd ℚ μ hrq) hne
  have hdeg := congrArg Polynomial.natDegree hq
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_mul (pow_ne_zero _ X_ne_zero) hne,
    natDegree_X_pow] at hdeg
  omega

section Blocks
variable {I J T : Type}

/-- One base row and column around a constant block require at most three dimensions. -/
theorem block_rank [Fintype J] (B : Matrix (Option I) (Option J) ℚ)
    (h : ∀ i j, B (some i) (some j) = -1) : B.rank ≤ 3 := by
  let U : Matrix (Option I) (Fin 3) ℚ := Matrix.of fun i =>
    match i with
    | none => ![1, 0, 0]
    | some r => ![0, B (some r) none, 1]
  let V : Matrix (Option J) (Fin 3) ℚ := Matrix.of fun j =>
    match j with
    | none => ![B none none, 1, 0]
    | some c => ![B none (some c), 0, -1]
  have he : B = U * Vᵀ := by
    ext i j
    rw [Matrix.mul_apply]
    cases i <;> cases j <;> simp [U, V, Fin.sum_univ_succ, h]
  rw [he]
  exact (rank_mul_le_left _ _).trans (by simpa using U.rank_le_card_width)

variable [Fintype T] [DecidableEq T]

/-- Scaled centering matrix, with one row and column per record. -/
def K (T : Type) [Fintype T] [DecidableEq T] : Matrix T T ℚ :=
  Matrix.of fun r s => (if r = s then (Fintype.card T : ℚ) else 0) - 1

/-- The base occupies column none. The unit directions occupy the columns indexed by some. -/
def basisMatrix (x : T → ℚ) (i : I → T) : Matrix T (Option I) ℚ :=
  Matrix.of fun r a => match a with
    | none => x r
    | some p => if r = i p then 1 else 0

def cross (X : Matrix T I ℚ) (Y : Matrix T J ℚ) : Matrix I J ℚ :=
  Xᵀ * K T * Y

theorem cross_block (x y : T → ℚ) (i : I → T) (j : J → T)
    (hd : ∀ a b, i a ≠ j b) (a : I) (b : J) :
    cross (basisMatrix x i) (basisMatrix y j) (some a) (some b) = -1 := by
  simp only [cross, Matrix.mul_apply, Matrix.transpose_apply]
  simp [basisMatrix, ite_mul, mul_ite, K, hd]

theorem cross_rank [Fintype J] (x y : T → ℚ) (i : I → T) (j : J → T)
    (hd : ∀ a b, i a ≠ j b) : (cross (basisMatrix x i) (basisMatrix y j)).rank ≤ 3 :=
  block_rank _ (cross_block x y i j hd)

end Blocks

/-! ## Matrix products and scaled centered sums -/
section Bilinear
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]

def bil (B : Matrix I J ℚ) (w : I → ℝ) (z : J → ℝ) := w ⬝ᵥ realify B *ᵥ z

theorem bil_flip (B : Matrix I J ℚ) (w : I → ℝ) (z : J → ℝ) : bil Bᵀ z w = bil B w z := by
  change z ⬝ᵥ (realify B)ᵀ *ᵥ w = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rfl

theorem bil_add_left (B : Matrix I J ℚ) (w u : I → ℝ) (z : J → ℝ) :
    bil B (w + u) z = bil B w z + bil B u z := add_dotProduct ..

theorem bil_add_right (B : Matrix I J ℚ) (w : I → ℝ) (z v : J → ℝ) :
    bil B w (z + v) = bil B w z + bil B w v := by
  simp only [bil, Matrix.mulVec_add, dotProduct_add]

theorem bil_smul_left (B : Matrix I J ℚ) (w : I → ℝ) (z : J → ℝ) (c : ℝ) :
    bil B (c • w) z = c * bil B w z := smul_dotProduct ..

theorem bil_smul_right (B : Matrix I J ℚ) (w : I → ℝ) (z : J → ℝ) (c : ℝ) :
    bil B w (c • z) = c * bil B w z := by
  simp only [bil, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

@[simp] theorem bil_zero_left (B : Matrix I J ℚ) (z : J → ℝ) : bil B 0 z = 0 := by simp [bil]
@[simp] theorem bil_zero_right (B : Matrix I J ℚ) (w : I → ℝ) : bil B w 0 = 0 := by simp [bil]

theorem bil_symm {B : Matrix I I ℚ} (hb : Bᵀ = B) (u v : I → ℝ) :
    bil B u v = bil B v u := by simpa [hb] using bil_flip B v u

omit [Fintype I] in
theorem cross_symm (X : Matrix T I ℚ) : (cross X X)ᵀ = cross X X := by
  have hk : (K T)ᵀ = K T := by
    ext i j
    simp [K, eq_comm]
  rw [cross, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hk,
    Matrix.mul_assoc]

theorem bil_cross (X : Matrix T I ℚ) (Y : Matrix T J ℚ) (w : I → ℝ) (z : J → ℝ) :
    bil (cross X Y) w z = bil (K T) (realify X *ᵥ w) (realify Y *ᵥ z) := by
  unfold cross bil
  rw [realify_mul, realify_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change w ⬝ᵥ (realify X)ᵀ *ᵥ _ = _
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem K_formula (x y : T → ℝ) :
    bil (K T) x y =
      Fintype.card T * (∑ i, x i * y i) - (∑ i, x i) * (∑ i, y i) := by
  have hv (i : T) : (realify (K T) *ᵥ y) i = (Fintype.card T : ℝ) * y i - ∑ j, y j := by
    simp [realify, K, Matrix.mulVec, dotProduct, sub_mul, apply_ite, ite_mul, Finset.sum_sub_distrib]
  simp only [bil, dotProduct, hv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem K_shift (x y : T → ℝ) (c : ℝ) :
    bil (K T) (x + c • (1 : T → ℝ)) y = bil (K T) x y := by
  simp only [K_formula, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

theorem K_symm (x y : T → ℝ) : bil (K T) x y = bil (K T) y x := by
  rw [K_formula, K_formula, mul_comm (∑ i, y i)]
  simp_rw [mul_comm (y _) (x _)]

theorem K_pairs (x : T → ℝ) :
    2 * bil (K T) x x = ∑ i, ∑ j, (x i - x j) ^ 2 := by
  have h (i j : T) : (x i - x j) ^ 2 = x i * x i - 2 * x i * x j + x j * x j := by ring
  simp only [K_formula, h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring_nf
  rw [← Finset.mul_sum]
  ring

theorem K_nonneg (x : T → ℝ) : 0 ≤ bil (K T) x x := by
  have h : 0 ≤ ∑ i, ∑ j, (x i - x j) ^ 2 := by positivity
  linarith only [h, K_pairs x]

theorem K_zero {x : T → ℝ} (h : bil (K T) x x = 0) (i j : T) : x i = x j := by
  have hs := K_pairs x
  rw [h, mul_zero, eq_comm] at hs
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hs i
    (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)).mp hi j
    (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)

end Bilinear

/-! ## Fixed unequal entries ensure positive scatter on the entire face -/
section Positive
variable {I T : Type} [Fintype I] [Fintype T] [DecidableEq T]

def Positive (G : Matrix I I ℚ) : Prop := ∀ w : I → ℝ, w ≠ 0 → 0 < bil G w w

theorem Positive.nonneg {G : Matrix I I ℚ} (h : Positive G) (w : I → ℝ) :
    0 ≤ bil G w w := by
  by_cases hw : w = 0
  · simp [hw]
  exact (h w hw).le

theorem Positive.eq_zero {G : Matrix I I ℚ} (h : Positive G) {w : I → ℝ}
    (hw : bil G w w = 0) : w = 0 := by
  by_contra hn
  exact (h w hn).ne' hw

theorem Positive.unit [DecidableEq I] {G : Matrix I I ℚ} (h : Positive G) :
    IsUnit G.det := by
  apply isUnit_iff_ne_zero.mpr
  intro hd
  obtain ⟨w, hw, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let e := algebraMap ℚ ℝ
  have ha : realify G *ᵥ (e ∘ w) = 0 := by
    ext i
    exact (e.map_mulVec G w i).symm.trans (by simp [he])
  have hz := h.eq_zero (w := e ∘ w) (by simp [bil, ha])
  apply hw
  ext i
  exact (algebraMap ℚ ℝ).injective ((congrFun hz i).trans (map_zero _).symm)

omit [Fintype T] in
theorem fixed_entry (x : T → ℚ) (i : I → T) (w : Option I → ℝ)
    (r : T) (hr : ∀ a, r ≠ i a) :
    (realify (basisMatrix x i) *ᵥ w) r = x r * w none := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, realify, basisMatrix, hr]

omit [Fintype T] in
theorem free_entry (x : T → ℚ) (i : I → T) (w : Option I → ℝ)
    (a : I) (hi : Function.Injective i) :
    (realify (basisMatrix x i) *ᵥ w) (i a) = x (i a) * w none + w (some a) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, realify, basisMatrix, hi.eq_iff,
    apply_ite, ite_mul]

/-- The fixed nonconstant entries may be different rows for the two columns. -/
def Fixed (x : T → ℚ) (i : I → T) : Prop :=
  Function.Injective i ∧ ∃ r s : T, (∀ a, r ≠ i a) ∧ (∀ a, s ≠ i a) ∧ x r ≠ x s

theorem Fixed.positive {x : T → ℚ} {i : I → T} (h : Fixed x i) :
    Positive (cross (basisMatrix x i) (basisMatrix x i)) := by
  obtain ⟨hi, r, s, hr, hs, hrs⟩ := h
  intro w hw
  rw [bil_cross]
  refine (K_nonneg _).lt_of_ne ?_
  intro he
  have hconst := K_zero he.symm
  have hx := hconst r s
  rw [fixed_entry x i w r hr, fixed_entry x i w s hs] at hx
  have hne : (x r : ℝ) ≠ x s := by exact_mod_cast hrs
  have hn : w none = 0 := by
    by_contra hn
    exact hne (mul_right_cancel₀ hn hx)
  apply hw
  funext a
  cases a with
  | none => exact hn
  | some a =>
    have hh := hconst (i a) r
    rw [fixed_entry x i w r hr, free_entry x i w a hi, hn] at hh
    simpa using hh

theorem cancel_left [DecidableEq I] {G : Matrix I I ℚ} (h : Positive G) (w : I → ℝ) :
    realify G⁻¹ *ᵥ (realify G *ᵥ w) = w := by
  rw [Matrix.mulVec_mulVec, ← realify_mul, Matrix.nonsing_inv_mul G h.unit, realify,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

end Positive

open Filter Topology

/-! ## A local positive maximum controls all homogeneous directions -/

/-- A quadratic through zero that is locally nonnegative has zero linear term
and nonnegative quadratic term. -/
theorem small_quadratic {a b : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t ^ 2 * a + t * b) :
    0 ≤ a ∧ b = 0 := by
  have hm : IsLocalMin (fun t : ℝ => t ^ 2 * a + t * b) 0 := by
    filter_upwards [h] with t ht
    simpa using ht
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 * a + t * b) b 0 := by
    simpa using! (((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const a).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const b)
  have hz := hm.hasDerivAt_eq_zero hd
  obtain ⟨t, ht, hp⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  change 0 < t at hp
  rw [hz, mul_zero, add_zero] at ht
  exact ⟨nonneg_of_mul_nonneg_right ht (sq_pos_of_pos hp), hz⟩

def ratio (F P Q : ℝ) := F / Real.sqrt (P * Q)

theorem ratio_sq {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) (F : ℝ) :
    (ratio F P Q) ^ 2 = F / P * (F / Q) := by
  unfold ratio
  rw [div_pow, Real.sq_sqrt (mul_pos hp hq).le, div_mul_div_comm, sq]

theorem quadratic_comparison {F P Q f p q : ℝ} (hf : 0 < F) (hp : 0 < P) (hq : 0 < Q)
    (hp' : 0 < p) (hq' : 0 < q) (hr : ratio f p q ≤ ratio F P Q) :
    0 ≤ F / P * p + F / Q * q - 2 * f := by
  have hle := (div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hp' hq'))).mp hr
  have hsq : (2 * (ratio F P Q * Real.sqrt (p * q))) ^ 2 ≤
      (F / P * p + F / Q * q) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hp' hq').le, ratio_sq hp hq]
    linarith only [sq_nonneg (F / P * p - F / Q * q)]
  have hu := le_of_sq_le_sq hsq (by positivity)
  linarith only [hu, hle]

section Local
variable {I J : Type} [Fintype I] [Fintype J]

/-- Only comparison along sufficiently short two-sided affine paths is needed. -/
def Local (G : Matrix I I ℚ) (H : Matrix J J ℚ) (B : Matrix I J ℚ)
    (w : I → ℝ) (z : J → ℝ) : Prop :=
  ∀ (u : I → ℝ) (v : J → ℝ), ∀ᶠ t : ℝ in 𝓝 0,
    let x := w + t • u
    let y := z + t • v
    0 < bil G x x ∧ 0 < bil H y y ∧
      ratio (bil B x y) (bil G x x) (bil H y y) ≤
        ratio (bil B w z) (bil G w w) (bil H z z)

def Dominates (G : Matrix I I ℚ) (H : Matrix J J ℚ) (B : Matrix I J ℚ) (α β : ℝ) : Prop :=
  ∀ (u : I → ℝ) (v : J → ℝ), 0 ≤ α * bil G u u + β * bil H v v - 2 * bil B u v

def Stationary (G : Matrix I I ℚ) (H : Matrix J J ℚ) (B : Matrix I J ℚ)
    (w : I → ℝ) (z : J → ℝ) (α β : ℝ) : Prop :=
  realify B *ᵥ z = α • (realify G *ᵥ w) ∧
  realify Bᵀ *ᵥ w = β • (realify H *ᵥ z)

variable {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
  {w : I → ℝ} {z : J → ℝ}

theorem Local.positive (hl : Local G H B w z) : 0 < bil G w w ∧ 0 < bil H z z := by
  have hh := (hl 0 0).self_of_nhds
  simpa using hh

/-- At a positive local maximum AM–GM supplies a locally nonnegative quadratic.
Its linear terms yield both stationarity equations and its quadratic terms control
every pair of directions, with no assumption of a simple eigenvalue. -/
theorem Local.certificate (hl : Local G H B w z) (hg : Gᵀ = G) (hh : Hᵀ = H)
    (hf : 0 < bil B w z) :
    Dominates G H B (bil B w z / bil G w w) (bil B w z / bil H z z) ∧
    Stationary G H B w z (bil B w z / bil G w w) (bil B w z / bil H z z) := by
  classical
  let α := bil B w z / bil G w w
  let β := bil B w z / bil H z z
  obtain ⟨hp, hq⟩ := hl.positive
  have ha : α * bil G w w = bil B w z := div_mul_cancel₀ _ hp.ne'
  have hb : β * bil H z z = bil B w z := div_mul_cancel₀ _ hq.ne'
  have hqf (u : I → ℝ) (v : J → ℝ) :
      0 ≤ α * bil G u u + β * bil H v v - 2 * bil B u v ∧
      2 * (α * bil G u w + β * bil H v z - bil B u z - bil B w v) = 0 := by
    apply small_quadratic
    filter_upwards [hl u v] with t ht
    obtain ⟨hp', hq', hr⟩ := ht
    have he := quadratic_comparison hf hp hq hp' hq' hr
    change 0 ≤ α * _ + β * _ - 2 * _ at he
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right,
      bil_symm hg w u, bil_symm hh z v] at he
    linarith only [he, ha, hb]
  refine ⟨fun u v => (hqf u v).1, ?_, ?_⟩
  · funext i
    have hi := (hqf (Pi.single i 1) 0).2
    simp only [bil_zero_left, bil_zero_right] at hi
    simp only [bil, single_dotProduct, one_mul] at hi
    change _ = α * _
    linarith only [hi]
  · funext j
    have hj := (hqf 0 (Pi.single j 1)).2
    rw [← bil_flip B w (Pi.single j 1)] at hj
    simp only [bil_zero_left] at hj
    simp only [bil, single_dotProduct, one_mul] at hj
    change _ = β * _
    linarith only [hj]

theorem Stationary.degree [DecidableEq I] [DecidableEq J] {α β : ℝ}
    (hs : Stationary G H B w z α β) (hg : Positive G) (hh : Positive H)
    (hw : w ≠ 0) (hn : α * β ≠ 0) : DegreeAtMost (α * β) B.rank := by
  let M := G⁻¹ * B * (H⁻¹ * Bᵀ)
  have he : realify M *ᵥ w = (α * β) • w := by
    unfold M
    simp only [realify_mul, ← Matrix.mulVec_mulVec]
    rw [hs.2, Matrix.mulVec_smul, cancel_left hh, Matrix.mulVec_smul, hs.1,
      Matrix.mulVec_smul, Matrix.mulVec_smul, cancel_left hg, smul_smul, mul_comm]
  exact (eigen_degree M hn hw he).mono
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end Local

/-! ## The two centered spans have trivial intersection -/
section Size
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]
  {X : Matrix T I ℚ} {Y : Matrix T J ℚ} {α β : ℝ}

theorem Dominates.intersection
    (hd : Dominates (cross X X) (cross Y Y) (cross X Y) α β)
    (ha : 0 < α) (hab : α * β < 1) (hx : Positive (cross X X)) (hy : Positive (cross Y Y))
    (u : I → ℝ) (v : J → ℝ) (c : ℝ)
    (he : realify X *ᵥ u = realify Y *ᵥ v + c • (1 : T → ℝ)) : u = 0 ∧ v = 0 := by
  have h1 : bil (cross X Y) u v = bil (cross Y Y) v v := by
    rw [bil_cross, he, K_shift, ← bil_cross]
  have h2 : bil (cross X X) u u = bil (cross Y Y) v v := by
    rw [bil_cross, he, K_shift, K_symm, K_shift, ← bil_cross]
  have hbound := hd u (α • v)
  rw [bil_smul_left, bil_smul_right, bil_smul_right, h1, h2] at hbound
  have hzero : v = 0 := by
    by_contra hn
    have hp := mul_pos (mul_pos ha (sub_pos.mpr hab)) (hy v hn)
    linarith only [hp, hbound]
  exact ⟨hx.eq_zero (by simp [h2, hzero]), hzero⟩

theorem Dominates.disjoint {x y : T → ℚ} {i : I → T} {j : J → T}
    (hd : Dominates (cross (basisMatrix x i) (basisMatrix x i))
      (cross (basisMatrix y j) (basisMatrix y j)) (cross (basisMatrix x i) (basisMatrix y j)) α β)
    (ha : 0 < α) (hab : α * β < 1) (hx : Fixed x i) (hy : Fixed y j) :
    ∀ a b, i a ≠ j b := by
  classical
  intro a b he
  have hp := hd.intersection ha hab hx.positive hy.positive
    (Pi.single (some a) 1) (Pi.single (some b) 1) 0 (by
      rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, zero_smul, add_zero]
      ext r
      simp [Matrix.col, realify, basisMatrix, he])
  have h0 := congrFun hp.1 (some a)
  simp at h0

omit [Fintype T] [DecidableEq T] in
def combined (X : Matrix T I ℚ) (Y : Matrix T J ℚ) :
    ((I → ℝ) × (J → ℝ) × ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun a := realify X *ᵥ a.1 - (realify Y *ᵥ a.2.1 + a.2.2 • (1 : T → ℝ))
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]
    abel
  map_smul' c a := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, smul_sub, smul_add,
      RingHom.id_apply, smul_eq_mul, mul_smul]

theorem Dominates.size [Nonempty T]
    (hd : Dominates (cross X X) (cross Y Y) (cross X Y) α β)
    (ha : 0 < α) (hab : α * β < 1) (hx : Positive (cross X X)) (hy : Positive (cross Y Y)) :
    Fintype.card I + Fintype.card J + 1 ≤ Fintype.card T := by
  have hi : Function.Injective (combined X Y) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v, c⟩ he
    change realify X *ᵥ u - (realify Y *ᵥ v + c • (1 : T → ℝ)) = 0 at he
    obtain ⟨rfl, rfl⟩ := hd.intersection ha hab hx hy u v c (sub_eq_zero.mp he)
    obtain ⟨r⟩ := ‹Nonempty T›
    have hc := congrFun he r
    simp at hc
    simp [hc]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, add_assoc] using h

end Size

/-! ## The zero and negative cases -/
section Signs
variable {I J : Type} [Fintype I] [Fintype J]

theorem ratio_flip (F P Q : ℝ) : ratio F P Q = ratio F Q P := by
  rw [ratio, mul_comm, ratio]

theorem Local.flip {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
    {w : I → ℝ} {z : J → ℝ} (hl : Local G H B w z) : Local H G Bᵀ z w := by
  intro v u
  filter_upwards [hl u v] with t ht
  refine ⟨ht.2.1, ht.1, ?_⟩
  rw [bil_flip, bil_flip, ratio_flip, ratio_flip (bil B w z)]
  exact ht.2.2

theorem Local.zero_form {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
    {w : I → ℝ} {z : J → ℝ} (hl : Local G H B w z) (hf : bil B w z = 0) :
    ∀ u v, bil B u v = 0 := by
  have hn (u : I → ℝ) (v : J → ℝ) : 0 ≤ -bil B u v := by
    refine (small_quadratic (b := -bil B u z - bil B w v) ?_).1
    filter_upwards [hl u v] with t ht
    obtain ⟨hp, hq, hr⟩ := ht
    rw [ratio, ratio, hf, zero_div, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hp hq))] at hr
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right] at hr
    linarith only [hr, hf]
  intro u v
  have h := hn ((-1 : ℝ) • u) v
  rw [bil_smul_left] at h
  linarith only [h, hn u v]

/-- At a negative local maximum a direction preserving the numerator would increase
one denominator in at least one of its two signs, unless the direction vanishes. -/
theorem Local.negative_direction {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
    {w : I → ℝ} {z : J → ℝ} (hl : Local G H B w z) (hf : bil B w z < 0)
    (hg : Positive G) (u : I → ℝ) (hu : bil B u z = 0) : u = 0 := by
  obtain ⟨hp, hq⟩ := hl.positive
  have hn : 0 ≤ -bil G u u := by
    refine (small_quadratic (b := -bil G u w - bil G w u) ?_).1
    filter_upwards [hl u 0] with t ht
    obtain ⟨hp', _, hr⟩ := ht
    simp only [smul_zero, add_zero, bil_add_left B, bil_smul_left B, hu, mul_zero] at hr
    rw [ratio, ratio, div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hp' hq))
      (Real.sqrt_pos.mpr (mul_pos hp hq))] at hr
    have hsq : Real.sqrt (bil G (w + t • u) (w + t • u) * bil H z z) ≤
        Real.sqrt (bil G w w * bil H z z) := le_of_mul_le_mul_left
      (by linarith only [hr]) (neg_pos.mpr hf)
    rw [Real.sqrt_le_sqrt_iff (mul_pos hp hq).le] at hsq
    have he := le_of_mul_le_mul_right hsq hq
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right] at he
    linarith only [he]
  exact hg.eq_zero (le_antisymm (neg_nonneg.mp hn) (hg.nonneg u))

theorem Local.no_free {G : Matrix (Option I) (Option I) ℚ} {H : Matrix J J ℚ}
    {B : Matrix (Option I) J ℚ} {w : Option I → ℝ} {z : J → ℝ}
    (hl : Local G H B w z) (hf : bil B w z < 0)
    (hg : Positive G) (hw : w none = 1) : IsEmpty I := by
  classical
  constructor
  intro i
  let u : Option I → ℝ := Pi.single (some i) 1
  let c := -(bil B u z / bil B w z)
  have he : u + c • w = 0 := hl.negative_direction hf hg _ (by
    unfold c
    rw [bil_add_left, bil_smul_left, neg_mul,
      div_mul_cancel₀ _ hf.ne, add_neg_cancel])
  have hc := congrFun he none
  simp [u, hw] at hc
  have ha := congrFun he (some i)
  simp [u, hc] at ha

end Signs

/-! ## Degree and necessary sample size on a face -/

/-- The size restriction is stated only when the squared value is irrational. -/
def Bound (n k : ℕ) (r : ℝ) : Prop :=
  DegreeAtMost (r ^ 2) 3 ∧
    (1 < (minpoly ℚ (r ^ 2)).natDegree → 2 * (minpoly ℚ (r ^ 2)).natDegree + 1 ≤ n ∧
      2 * (minpoly ℚ (r ^ 2)).natDegree ≤ k + 2)

theorem Bound.rational {n k : ℕ} {r : ℝ} (q : ℚ) (h : r ^ 2 = (q : ℝ)) : Bound n k r := by
  change r ^ 2 = algebraMap ℚ ℝ q at h
  rw [Bound, DegreeAtMost, h, minpoly.eq_X_sub_C]
  simp only [natDegree_X_sub_C]
  exact ⟨⟨isIntegral_algebraMap, by decide⟩, by simp⟩

theorem Bound.neg {n k : ℕ} {r : ℝ} (h : Bound n k r) : Bound n k (-r) := by
  simpa [Bound] using h

theorem Bound.summary {n k : ℕ} {r : ℝ} (h : Bound n k r) :
    DegreeAtMost (r ^ 2) 3 ∧ DegreeAtMost r 6 ∧
      (4 ≤ (minpoly ℚ r).natDegree → 5 ≤ n ∧ 2 ≤ k) ∧
      (6 ≤ (minpoly ℚ r).natDegree → 7 ≤ n ∧ 4 ≤ k) := by
  have he := h.1
  have hx : DegreeAtMost (r ^ 2) (minpoly ℚ (r ^ 2)).natDegree := ⟨he.1, le_rfl⟩
  have hl := hx.of_square.2
  have hs := h.2
  exact ⟨he, he.of_square, by omega, by omega⟩

section Upper
variable {I J T : Type} [Fintype I] [Fintype J] [Fintype T] [DecidableEq T]

theorem bil_corner [IsEmpty I] [IsEmpty J] (B : Matrix (Option I) (Option J) ℚ)
    {w : Option I → ℝ} {z : Option J → ℝ} (hw : w none = 1) (hz : z none = 1) :
    bil B w z = B none none := by
  simp only [bil, Matrix.mulVec, dotProduct, Fintype.sum_option, hw, hz]
  simp [realify]

theorem Local.negative_bound {G : Matrix (Option I) (Option I) ℚ}
    {H : Matrix (Option J) (Option J) ℚ} {B : Matrix (Option I) (Option J) ℚ}
    {w : Option I → ℝ} {z : Option J → ℝ} {n k : ℕ}
    (hl : Local G H B w z) (hf : bil B w z < 0)
    (hg : Positive G) (hh : Positive H) (hw : w none = 1) (hz : z none = 1) :
    Bound n k (ratio (bil B w z) (bil G w w) (bil H z z)) := by
  have : IsEmpty I := hl.no_free hf hg hw
  have : IsEmpty J := hl.flip.no_free (by rwa [bil_flip]) hh hz
  refine Bound.rational (B none none / G none none * (B none none / H none none)) ?_
  rw [ratio_sq hl.positive.1 hl.positive.2, bil_corner B hw hz, bil_corner G hw hw,
    bil_corner H hz hz]
  push_cast
  rfl

theorem K_cauchy (x y : T → ℝ) (hp : 0 < bil (K T) x x) (hq : 0 < bil (K T) y y) :
    (ratio (bil (K T) x y) (bil (K T) x x) (bil (K T) y y)) ^ 2 ≤ 1 := by
  have hn := K_nonneg (bil (K T) x x • y + (-bil (K T) x y) • x)
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, K_symm y x] at hn
  rw [ratio_sq hp hq, div_mul_div_comm, div_le_iff₀ (mul_pos hp hq)]
  exact le_of_mul_le_mul_left (by linarith only [hn]) hp

theorem local_bound {x y : T → ℚ} {i : I → T} {j : J → T}
    (hx : Fixed x i) (hy : Fixed y j) {k : ℕ}
    (hk : (∀ a b, i a ≠ j b) → Fintype.card I + Fintype.card J ≤ k)
    {w : Option I → ℝ} {z : Option J → ℝ} (hw : w none = 1) (hz : z none = 1)
    (hl : Local (cross (basisMatrix x i) (basisMatrix x i))
      (cross (basisMatrix y j) (basisMatrix y j)) (cross (basisMatrix x i) (basisMatrix y j)) w z) :
    Bound (Fintype.card T) k
      (ratio (bil (cross (basisMatrix x i) (basisMatrix y j)) w z)
        (bil (cross (basisMatrix x i) (basisMatrix x i)) w w)
        (bil (cross (basisMatrix y j) (basisMatrix y j)) z z)) := by
  classical
  have : Nonempty T := ⟨hx.2.choose⟩
  let X := basisMatrix x i
  let Y := basisMatrix y j
  let G := cross X X
  let H := cross Y Y
  let B := cross X Y
  let r := ratio (bil B w z) (bil G w w) (bil H z z)
  change Local G H B w z at hl
  change Bound (Fintype.card T) k r
  rcases lt_trichotomy (bil B w z) 0 with hf | hf | hf
  · exact hl.negative_bound hf hx.positive hy.positive hw hz
  · exact Bound.rational 0 (by simp [r, ratio, hf])
  obtain ⟨hp,hq⟩ := hl.positive
  have hc : r ^ 2 ≤ 1 := by
    unfold r G H B
    rw [bil_cross, bil_cross, bil_cross]
    exact K_cauchy _ _ (by rwa [← bil_cross]) (by rwa [← bil_cross])
  rcases hc.eq_or_lt with he | he
  · exact Bound.rational 1 (by simpa using he)
  have hsq : r ^ 2 = bil B w z / bil G w w * (bil B w z / bil H z z) := ratio_sq hp hq _
  rw [hsq] at he
  obtain ⟨hd, hs⟩ := hl.certificate (cross_symm X) (cross_symm Y) hf
  have ha := div_pos hf hp
  have hb := div_pos hf hq
  have hne : w ≠ 0 := by intro hw0; simp [hw0] at hw
  have heig := hs.degree hx.positive hy.positive hne (mul_pos ha hb).ne'
  have hr : DegreeAtMost (r ^ 2) B.rank := hsq.symm ▸ heig
  have hdis := hd.disjoint ha he hx hy
  refine ⟨hr.mono (cross_rank _ _ _ _ hdis), ?_⟩
  intro _
  have hsize := hd.size ha he hx.positive hy.positive
  have hr1 := hr.2.trans B.rank_le_card_width
  have hr2 := hr.2.trans B.rank_le_card_height
  have hcount := hk hdis
  rw [Fintype.card_option] at hr1 hr2
  rw [Fintype.card_option, Fintype.card_option] at hsize
  omega

end Upper

/-! ## Rational intervals and the face of a particular feasible column -/

/-- Each coordinate has rational lower and upper bounds. At least two coordinates are
fixed at different values. The intervals in the other column may be different. -/
structure Intervals (T : Type) where
  lo : T → ℚ
  hi : T → ℚ
  valid : ∀ r, lo r ≤ hi r
  fixed : ∃ r s, lo r = hi r ∧ lo s = hi s ∧ lo r ≠ lo s

namespace Intervals
variable {T : Type} (D : Intervals T)

/-- Feasibility allows both endpoints of every interval. -/
def Allows (x : T → ℝ) : Prop := ∀ r, (D.lo r : ℝ) ≤ x r ∧ x r ≤ D.hi r

abbrev Free (x : T → ℝ) := {r : T // (D.lo r : ℝ) < x r ∧ x r < D.hi r}

def base (x : T → ℝ) (r : T) : ℚ :=
  if (D.lo r : ℝ) < x r ∧ x r < D.hi r then 0
  else if x r = D.lo r then D.lo r else D.hi r

def coord (x : T → ℝ) : Option (D.Free x) → ℝ
  | none => 1
  | some i => x i.val

theorem fixed_base (x : T → ℝ) : Fixed (D.base x) (fun i : D.Free x => i.val) := by
  obtain ⟨r, s, hr, hs, hrs⟩ := D.fixed
  have h (a : T) (ha : D.lo a = D.hi a) : ∀ i : D.Free x, a ≠ i.val := by
    rintro ⟨i, h1, h2⟩ he
    change a = i at he
    subst i
    rw [ha] at h1
    exact (not_lt.mpr h2.le) h1
  have hb (a : T) (ha : D.lo a = D.hi a) : D.base x a = D.lo a := by
    unfold base
    split_ifs <;> first | rfl | exact ha.symm | (rw [ha] at *; linarith)
  exact ⟨Subtype.val_injective, r, s, h r hr, h s hs, by rwa [hb r hr, hb s hs]⟩

variable {D} {x : T → ℝ}

theorem Allows.bound (hx : D.Allows x) (r : T)
    (hr : ¬ ((D.lo r : ℝ) < x r ∧ x r < D.hi r)) : (D.base x r : ℝ) = x r := by
  rw [base, ite_eq_right hr]
  split_ifs with h
  · exact h.symm
  · exact le_antisymm (le_of_not_gt (fun hu => hr ⟨lt_of_le_of_ne (hx r).1 (Ne.symm h), hu⟩))
      (hx r).2

variable [Fintype T] [DecidableEq T]

abbrev design (D : Intervals T) (x : T → ℝ) : Matrix T (Option (D.Free x)) ℚ :=
  basisMatrix (D.base x) (fun i : D.Free x => i.val)

theorem Allows.represent (hx : D.Allows x) : realify (D.design x) *ᵥ D.coord x = x := by
  funext r
  by_cases hr : (D.lo r : ℝ) < x r ∧ x r < D.hi r
  · have hm := free_entry (D.base x) (fun i : D.Free x => i.val) (D.coord x)
      ⟨r, hr⟩ Subtype.val_injective
    simpa [design, base, hr, coord] using hm
  · have h : ∀ i : D.Free x, r ≠ i.val := by
      rintro ⟨a, ha⟩ he
      change r = a at he
      exact hr (he.symm ▸ ha)
    rw [design, fixed_entry _ _ _ r h, hx.bound r hr, coord, mul_one]

def normalize (D : Intervals T) (x : T → ℝ) (w : Option (D.Free x) → ℝ) :=
  (w none)⁻¹ • (realify (D.design x) *ᵥ w)

theorem Allows.normalize_self (hx : D.Allows x) {c : ℝ} (hc : 0 < c) :
    D.normalize x (c • D.coord x) = x := by
  rw [normalize, Matrix.mulVec_smul, hx.represent, Pi.smul_apply, smul_eq_mul, coord,
    mul_one, inv_smul_smul₀ hc.ne']

theorem Allows.nearby (hx : D.Allows x) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ w in 𝓝 (c • D.coord x), 0 < w none ∧ D.Allows (D.normalize x w) := by
  let a := c • D.coord x
  have ha : 0 < a none := by simp [a, coord, hc]
  have hpos : ∀ᶠ w in 𝓝 a, 0 < w none :=
    (continuous_apply _).continuousAt.eventually (lt_mem_nhds ha)
  have hmat : Continuous (fun w => realify (D.design x) *ᵥ w) :=
    (realify (D.design x)).mulVecLin.continuous_of_finiteDimensional
  have hn : ContinuousAt (D.normalize x) a :=
    ((continuous_apply _).continuousAt.inv₀ ha.ne').smul hmat.continuousAt
  refine hpos.and ?_
  unfold Allows
  apply eventually_all.mpr
  intro r
  by_cases hr : (D.lo r : ℝ) < x r ∧ x r < D.hi r
  · have ht : ContinuousAt (fun w => D.normalize x w r) a :=
      (continuous_apply _).continuousAt.comp hn
    have hh : D.normalize x a r ∈ Set.Ioo (D.lo r : ℝ) (D.hi r) := by
      unfold a
      rw [hx.normalize_self hc]
      exact hr
    filter_upwards [ht.eventually (isOpen_Ioo.eventually_mem hh)] with w hw
    exact ⟨hw.1.le, hw.2.le⟩
  · have h : ∀ i : D.Free x, r ≠ i.val := by
      rintro ⟨a, ha⟩ he
      change r = a at he
      exact hr (he.symm ▸ ha)
    filter_upwards [hpos] with w hw
    have he : D.normalize x w r = x r := by
      rw [normalize, Pi.smul_apply, smul_eq_mul, design, fixed_entry _ _ _ r h, hx.bound r hr]
      field_simp
    rw [he]
    exact hx r

end Intervals

section Count
variable {T : Type} [Fintype T] (D E : Intervals T)

/-- Count precisely the rows in which at least one coordinate can vary. -/
abbrev Movable := {i : T // D.lo i < D.hi i ∨ E.lo i < E.hi i}

def movableCount := Fintype.card (Movable D E)

theorem free_count (x y : T → ℝ) (hd : ∀ a : D.Free x, ∀ b : E.Free y, a.val ≠ b.val) :
    Fintype.card (D.Free x) + Fintype.card (E.Free y) ≤ movableCount D E := by
  let f : D.Free x ⊕ E.Free y → Movable D E
    | .inl i => ⟨i.val, Or.inl (Rat.cast_lt.mp (i.property.1.trans i.property.2))⟩
    | .inr j => ⟨j.val, Or.inr (Rat.cast_lt.mp (j.property.1.trans j.property.2))⟩
  have hi : Function.Injective f := by
    intro a b he
    have hv := congrArg Subtype.val he
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (Subtype.ext hv)
      | inr b => exact (hd a b hv).elim
    | inr a =>
      cases b with
      | inl b => exact (hd b a hv.symm).elim
      | inr b => exact congrArg Sum.inr (Subtype.ext hv)
  simpa only [movableCount, Fintype.card_sum] using Fintype.card_le_of_injective f hi

end Count

/-! ## Transfer between interval data and the homogeneous face -/
section Table
variable {T : Type} [Fintype T] [DecidableEq T]

/-- Pearson's coefficient using scaled centered sums, as in K_formula. -/
def pearson (x y : T → ℝ) := ratio (bil (K T) x y) (bil (K T) x x) (bil (K T) y y)

def values (D E : Intervals T) : Set ℝ :=
  {r | ∃ x y : T → ℝ, D.Allows x ∧ E.Allows y ∧ r = pearson x y}

variable {D E : Intervals T} {x y : T → ℝ}

theorem Intervals.Allows.scatter (hx : D.Allows x) : 0 < bil (K T) x x := by
  have hn : D.coord x ≠ 0 := by
    intro he
    have h := congrFun he none
    simp [Intervals.coord] at h
  have h := (D.fixed_base x).positive _ hn
  rw [bil_cross] at h
  simpa only [hx.represent] using h

theorem pearson_smul (x y : T → ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    pearson (c • x) (d • y) = pearson x y := by
  simp only [pearson, ratio, bil_smul_left, bil_smul_right]
  rw [show c * (c * bil (K T) x x) * (d * (d * bil (K T) y y)) =
        (c * d) ^ 2 * (bil (K T) x x * bil (K T) y y) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hc hd).le,
      ← mul_assoc, mul_comm d c, mul_div_mul_left _ _ (mul_pos hc hd).ne']

theorem pearson_normalize {w : Option (D.Free x) → ℝ} {z : Option (E.Free y) → ℝ}
    (hw : 0 < w none) (hz : 0 < z none) :
    pearson (D.normalize x w) (E.normalize y z) =
      ratio (bil (cross (D.design x) (E.design y)) w z)
        (bil (cross (D.design x) (D.design x)) w w)
        (bil (cross (E.design y) (E.design y)) z z) := by
  rw [Intervals.normalize, Intervals.normalize, pearson_smul _ _ (inv_pos.mpr hw) (inv_pos.mpr hz),
    bil_cross, bil_cross, bil_cross]
  rfl

theorem pearson_represent (hx : D.Allows x) (hy : E.Allows y) :
    pearson x y = ratio (bil (cross (D.design x) (E.design y)) (D.coord x) (E.coord y))
      (bil (cross (D.design x) (D.design x)) (D.coord x) (D.coord x))
      (bil (cross (E.design y) (E.design y)) (E.coord y) (E.coord y)) := by
  rw [bil_cross, bil_cross, bil_cross, hx.represent, hy.represent]
  rfl

theorem Intervals.Allows.path (hx : D.Allows x) (u : Option (D.Free x) → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < (D.coord x + t • u) none ∧
      D.Allows (D.normalize x (D.coord x + t • u)) := by
  have hc : Continuous (fun t : ℝ => D.coord x + t • u) := by fun_prop
  have ht : Tendsto (fun t : ℝ => D.coord x + t • u) (𝓝 0)
      (𝓝 ((1 : ℝ) • D.coord x)) := by
    simpa using hc.tendsto 0
  exact ht.eventually (hx.nearby one_pos)

theorem face_local (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) :
    Local (cross (D.design x) (D.design x)) (cross (E.design y) (E.design y))
      (cross (D.design x) (E.design y)) (D.coord x) (E.coord y) := by
  intro u v
  filter_upwards [hx.path u, hy.path v] with t hx' hy'
  obtain ⟨hw, ha⟩ := hx'
  obtain ⟨hz, hb⟩ := hy'
  have hwi : D.coord x + t • u ≠ 0 := by intro h; rw [h] at hw; exact lt_irrefl _ hw
  have hzi : E.coord y + t • v ≠ 0 := by intro h; rw [h] at hz; exact lt_irrefl _ hz
  refine ⟨(D.fixed_base x).positive _ hwi, (E.fixed_base y).positive _ hzi, ?_⟩
  rw [← pearson_normalize hw hz, ← pearson_represent hx hy]
  exact hm.2 ⟨_, _, ha, hb, rfl⟩

theorem greatest_bound {r : ℝ} (hm : IsGreatest (values D E) r) :
    Bound (Fintype.card T) (movableCount D E) r := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hm.1
  rw [pearson_represent hx hy]
  exact local_bound (D.fixed_base x) (E.fixed_base y) (free_count D E x y) rfl rfl
    (face_local hx hy hm)

end Table

/-! ## Existence and reflection -/
section Compact

variable {T : Type} (D E : Intervals T)

def Intervals.carrier (D : Intervals T) : Set (T → ℝ) :=
  Set.Icc (fun t => (D.lo t : ℝ)) (fun t => (D.hi t : ℝ))

theorem Intervals.mem_iff (D : Intervals T) {x : T → ℝ} :
    x ∈ D.carrier ↔ D.Allows x := by
  exact ⟨fun h r => ⟨h.1 r, h.2 r⟩, fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩⟩

theorem Intervals.feasible (D : Intervals T) : D.Allows (fun t => (D.lo t : ℝ)) := by
  intro t
  exact ⟨le_rfl, Rat.cast_le.mpr (D.valid t)⟩

def Intervals.reflect (D : Intervals T) : Intervals T where
  lo t := -D.hi t
  hi t := -D.lo t
  valid t := neg_le_neg (D.valid t)
  fixed := by
    obtain ⟨r, s, hr, hs, hne⟩ := D.fixed
    exact ⟨r, s, by simp [hr], by simp [hs], by simpa [← hr, ← hs]⟩

theorem Intervals.reflect_iff (D : Intervals T) (x : T → ℝ) :
    D.reflect.Allows (-x) ↔ D.Allows x := by
  simp [Intervals.Allows, Intervals.reflect, and_comm]

variable [Fintype T] [DecidableEq T]

theorem pearson_neg (x y : T → ℝ) : pearson x (-y) = -pearson x y := by
  simp [pearson, ratio, K_formula, Finset.sum_neg_distrib]
  ring

theorem values_reflect (r : ℝ) : -r ∈ values D E.reflect ↔ r ∈ values D E := by
  constructor
  · rintro ⟨x, y, hx, hy, hr⟩
    exact ⟨x, -y, hx, (E.reflect_iff (-y)).mp (by simpa), by rw [pearson_neg, ← hr, neg_neg]⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, -y, hx, (E.reflect_iff y).mpr hy, (pearson_neg x y).symm⟩

theorem least_reflect {D E : Intervals T} {r : ℝ} (hm : IsLeast (values D E) r) :
    IsGreatest (values D E.reflect) (-r) := by
  refine ⟨(values_reflect D E r).mpr hm.1, ?_⟩
  intro a ha
  have he := hm.2 ((values_reflect D E (-a)).mp (by simpa))
  linarith only [he]

theorem least_bound {D E : Intervals T} {r : ℝ} (hm : IsLeast (values D E) r) :
    Bound (Fintype.card T) (movableCount D E) r := by
  have hc : movableCount D E.reflect = movableCount D E := by
    apply Fintype.card_congr (Equiv.subtypeEquivProp _)
    funext i
    simp [Intervals.reflect]
  simpa only [hc, neg_neg] using (greatest_bound (least_reflect hm)).neg

theorem nonempty_values : (values D E).Nonempty :=
  ⟨_, _, _, D.feasible, E.feasible, rfl⟩

theorem values_image :
    values D E = (fun p : (T → ℝ) × (T → ℝ) => pearson p.1 p.2) ''
      (D.carrier ×ˢ E.carrier) := by
  ext r
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨(x, y), ⟨D.mem_iff.mpr hx, E.mem_iff.mpr hy⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, y, D.mem_iff.mp hx, E.mem_iff.mp hy, rfl⟩

theorem continuous_K {A : Type} [TopologicalSpace A] {f g : A → T → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => bil (K T) (f a) (g a)) := by
  simp_rw [K_formula]
  fun_prop

theorem continuous_objective :
    ContinuousOn (fun p : (T → ℝ) × (T → ℝ) => pearson p.1 p.2)
      (D.carrier ×ˢ E.carrier) := by
  apply (continuous_K continuous_fst continuous_snd).continuousOn.div
    ((continuous_K continuous_fst continuous_fst).mul
      (continuous_K continuous_snd continuous_snd)).sqrt.continuousOn
  intro p hp
  exact (Real.sqrt_pos.mpr (mul_pos (D.mem_iff.mp hp.1).scatter (E.mem_iff.mp hp.2).scatter)).ne'

theorem compact_values : IsCompact (values D E) := by
  rw [values_image]
  exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (continuous_objective D E)

theorem interval_values {D E : Intervals T} {a b : ℝ} (ha : IsLeast (values D E) a)
    (hb : IsGreatest (values D E) b) : values D E = Set.Icc a b := by
  have hconv : Convex ℝ (D.carrier ×ˢ E.carrier) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hcon : IsPreconnected (values D E) := by
    rw [values_image]
    exact hconv.isPreconnected.image _ (continuous_objective D E)
  exact Set.Subset.antisymm (fun _ hr => ⟨ha.2 hr, hb.2 hr⟩)
    (hcon.ordConnected.out ha.1 hb.1)

theorem endpoints :
    (∃ r, IsLeast (values D E) r) ∧ (∃ r, IsGreatest (values D E) r) :=
  ⟨(compact_values D E).exists_isLeast (nonempty_values D E),
    (compact_values D E).exists_isGreatest (nonempty_values D E)⟩

end Compact

/-! ## Simultaneous approximation preserving all linear relations over a subfield -/

/-- Map each element of a vector-space basis to a sequence of rational approximations
and extend linearly over L. Each vector has finite support, giving pointwise convergence. -/
theorem linear_approx (L : IntermediateField ℚ ℝ) :
    ∃ f : ℕ → (ℝ →ₗ[L] ℝ), ∀ x : ℝ, (∀ n, f n x ∈ L) ∧
      Tendsto (fun n => f n x) atTop (𝓝 x) := by
  classical
  choose q _ _ hq using Real.exists_seq_rat_strictMono_tendsto
  let b := Module.Free.chooseBasis L ℝ
  let f : ℕ → (ℝ →ₗ[L] ℝ) := fun n => b.constr L (fun i => (q (b i) n : ℝ))
  refine ⟨f, ?_⟩
  intro x
  have hx : x ∈ Submodule.span L (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    simp only [f, Module.Basis.constr_basis]
    exact ⟨fun n => SubfieldClass.ratCast_mem L _, hq (b i)⟩
  | zero => simp
  | add x y _ _ h k =>
    simp only [map_add]
    exact ⟨fun n => add_mem (h.1 n) (k.1 n), h.2.add k.2⟩
  | smul a x _ h =>
    have he (y : ℝ) : a • y = (a : ℝ) * y := rfl
    simp only [map_smul]
    simp only [he]
    exact ⟨fun n => mul_mem a.property (h.1 n), tendsto_const_nhds.mul h.2⟩

section Approx
variable {L : IntermediateField ℚ ℝ} {I J : Type} [Fintype I] [Fintype J]

theorem linear_mul (f : ℝ →ₗ[L] ℝ) {a : ℝ} (ha : a ∈ L) (x : ℝ) :
    f (a * x) = a * f x := f.map_smul (⟨a, ha⟩ : L) x

omit [Fintype I] in
theorem linear_matrix (f : ℝ →ₗ[L] ℝ) (B : Matrix I J ℚ) (v : J → ℝ) :
    f ∘ (realify B *ᵥ v) = realify B *ᵥ (f ∘ v) := by
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, map_sum]
  exact Finset.sum_congr rfl fun j _ => linear_mul f (SubfieldClass.ratCast_mem L (B i j)) (v j)

/-- Rescale the second vector. The only remaining coefficient is the squared endpoint,
so the equations are linear over the desired field. -/
theorem Stationary.scale {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
    {w : I → ℝ} {z : J → ℝ} {α β : ℝ} (h : Stationary G H B w z α β) :
    Stationary G H B w (β • z) (α * β) 1 := by
  constructor
  · rw [Matrix.mulVec_smul, h.1, smul_smul, mul_comm]
  · rw [Matrix.mulVec_smul, h.2, one_smul]

theorem Stationary.map {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
    {w : I → ℝ} {z : J → ℝ} {μ : ℝ} (h : Stationary G H B w z μ 1)
    (f : ℝ →ₗ[L] ℝ) (hμ : μ ∈ L) :
    Stationary G H B (f ∘ w) (f ∘ z) μ 1 := by
  constructor
  · rw [← linear_matrix, ← linear_matrix, h.1]
    ext i
    exact linear_mul f hμ _
  · rw [← linear_matrix, ← linear_matrix, h.2, one_smul, one_smul]

theorem Stationary.attains {G : Matrix I I ℚ} {H : Matrix J J ℚ} {B : Matrix I J ℚ}
    {w : I → ℝ} {z : J → ℝ} {r : ℝ} (h : Stationary G H B w z (r ^ 2) 1)
    (hr : 0 < r) (hp : 0 < bil G w w) (hq : 0 < bil H z z) :
    ratio (bil B w z) (bil G w w) (bil H z z) = r := by
  have he : bil B w z = r ^ 2 * bil G w w := by
    rw [bil, h.1, dotProduct_smul]
    rfl
  have hg : bil B w z = bil H z z := by
    rw [← bil_flip, bil, h.2, one_smul]
    rfl
  have hsq : ratio (bil B w z) (bil G w w) (bil H z z) ^ 2 = r ^ 2 := by
    rw [ratio_sq hp hq, div_eq_of_eq_mul hp.ne' he, hg, div_self hq.ne', mul_one]
  have hpos : 0 < ratio (bil B w z) (bil G w w) (bil H z z) := by
    rw [hg, ratio]
    positivity
  exact (sq_eq_sq₀ hpos.le hr.le).mp hsq

end Approx

/-! ## Attaining coordinates in the field of the squared endpoint -/
section Witness

variable {T : Type} [Fintype T] [DecidableEq T]
  {D E : Intervals T} {x y : T → ℝ} {L : IntermediateField ℚ ℝ}

def AttainedIn (D E : Intervals T) (r : ℝ) (L : IntermediateField ℚ ℝ) : Prop :=
  ∃ x y : T → ℝ, D.Allows x ∧ E.Allows y ∧ pearson x y = r ∧
    (∀ i, x i ∈ L) ∧ (∀ i, y i ∈ L)

omit [Fintype T] [DecidableEq T] in
theorem Intervals.Allows.fixed_mem (hx : D.Allows x) (h : IsEmpty (D.Free x)) (r : T) :
    x r ∈ L := by
  rw [← hx.bound r (fun hr => h.false ⟨r, hr⟩)]
  exact SubfieldClass.ratCast_mem L _

theorem Intervals.normalize_mem (f : ℝ →ₗ[L] ℝ) (hf : ∀ a, f a ∈ L)
    (w : Option (D.Free x) → ℝ) (r : T) : D.normalize x (f ∘ w) r ∈ L := by
  rw [Intervals.normalize, Pi.smul_apply, smul_eq_mul, ← linear_matrix]
  exact mul_mem (inv_mem (hf _)) (hf _)

theorem approximate_pair (hx : D.Allows x) (hy : E.Allows y) (L : IntermediateField ℚ ℝ)
    {c r : ℝ} (hc : 0 < c)
    (he : ∀ f : ℝ →ₗ[L] ℝ,
      let w := f ∘ D.coord x
      let z := f ∘ (c • E.coord y)
      0 < w none → 0 < z none →
      ratio (bil (cross (D.design x) (E.design y)) w z)
        (bil (cross (D.design x) (D.design x)) w w)
        (bil (cross (E.design y) (E.design y)) z z) = r) :
    AttainedIn D E r L := by
  obtain ⟨f, hf⟩ := linear_approx L
  have hxlim : Tendsto (fun n => f n ∘ D.coord x) atTop (𝓝 (D.coord x)) :=
    tendsto_pi_nhds.mpr (fun i => (hf (D.coord x i)).2)
  have hylim : Tendsto (fun n => f n ∘ (c • E.coord y)) atTop (𝓝 (c • E.coord y)) :=
    tendsto_pi_nhds.mpr (fun i => (hf ((c • E.coord y) i)).2)
  have h0 := hx.nearby (one_pos : (0 : ℝ) < 1)
  rw [one_smul] at h0
  have h1 := hxlim.eventually h0
  have h2 := hylim.eventually (hy.nearby hc)
  obtain ⟨n, ⟨hp, ha⟩, ⟨hq, hb⟩⟩ := (h1.and h2).exists
  refine ⟨_, _, ha, hb, ?_, Intervals.normalize_mem (f n) (fun a => (hf a).1 n) _,
    Intervals.normalize_mem (f n) (fun a => (hf a).1 n) _⟩
  rw [pearson_normalize hp hq]
  exact he (f n) hp hq

theorem greatest_witness {r : ℝ} (hm : IsGreatest (values D E) r)
    (hL : r ^ 2 ∈ L) : AttainedIn D E r L := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hm.1
  let w := D.coord x
  let z := E.coord y
  let X := D.design x
  let Y := E.design y
  let G := cross X X
  let H := cross Y Y
  let B := cross X Y
  have hl : Local G H B w z := face_local hx hy hm
  have hg : Positive G := (D.fixed_base x).positive
  have hh : Positive H := (E.fixed_base y).positive
  have hr : pearson x y = ratio (bil B w z) (bil G w w) (bil H z z) := pearson_represent hx hy
  rcases lt_trichotomy (bil B w z) 0 with hf | hf | hf
  · have h1 : IsEmpty (D.Free x) := hl.no_free hf hg rfl
    have h2 : IsEmpty (E.Free y) := hl.flip.no_free (by rwa [bil_flip]) hh rfl
    exact ⟨x, y, hx, hy, rfl, hx.fixed_mem h1, hy.fixed_mem h2⟩
  · refine approximate_pair hx hy L one_pos ?_
    intro f u v _ _
    change ratio (bil B u v) _ _ = pearson x y
    rw [hl.zero_form hf, hr, hf, ratio, ratio, zero_div, zero_div]
  obtain ⟨hp,hq⟩ := hl.positive
  have hs := (hl.certificate (cross_symm X) (cross_symm Y) hf).2.scale
  have hs' : Stationary G H B w ((bil B w z / bil H z z) • z) (pearson x y ^ 2) 1 := by
    rw [hr, ratio_sq hp hq]
    exact hs
  have hpositive : 0 < pearson x y := by rw [hr, ratio]; positivity
  refine approximate_pair hx hy L (div_pos hf hq) ?_
  intro f u v hu hv
  have hu' : u ≠ 0 := by intro h; rw [h] at hu; exact lt_irrefl _ hu
  have hv' : v ≠ 0 := by intro h; rw [h] at hv; exact lt_irrefl _ hv
  exact (hs'.map f hL).attains hpositive (hg u hu') (hh v hv')

theorem least_witness {r : ℝ} (hm : IsLeast (values D E) r)
    (hL : r ^ 2 ∈ L) : AttainedIn D E r L := by
  obtain ⟨x,y,hx,hy,he,h1,h2⟩ := greatest_witness (least_reflect hm)
    (L := L) (by simpa using hL)
  exact ⟨x, -y, hx, (E.reflect_iff _).mp (by simpa), by rw [pearson_neg, he, neg_neg],
    h1, fun i => neg_mem (h2 i)⟩

end Witness

section Centered
variable {T : Type} [Fintype T] [DecidableEq T]

def mean (x : T → ℝ) := (∑ i, x i) / Fintype.card T

def centered (x y : T → ℝ) := ∑ i, (x i - mean x) * (y i - mean y)

variable [Nonempty T]

theorem K_centered (x y : T → ℝ) :
    bil (K T) x y = Fintype.card T * centered x y := by
  have hn : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have h (i : T) : (x i - mean x) * (y i - mean y) =
      x i * y i - x i * mean y - mean x * y i + mean x * mean y := by ring
  simp only [K_formula, centered, h, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold mean
  field_simp
  ring

theorem pearson_eq (x y : T → ℝ) :
    pearson x y = centered x y / Real.sqrt (centered x x * centered y y) := by
  have hn : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  rw [pearson, ratio, K_centered, K_centered, K_centered, mul_mul_mul_comm,
    Real.sqrt_mul (mul_pos hn hn).le, Real.sqrt_mul_self hn.le, mul_div_mul_left _ _ hn.ne']

end Centered

/-! ## Main theorem for independently specified rational rectangles -/

theorem DegreeAtMost.neg {x : ℝ} {d : ℕ} (h : DegreeAtMost x d) :
    DegreeAtMost (-x) d := by
  have hm := minpoly.ne_zero h.1
  have ha : aeval (-x) ((minpoly ℚ x).comp (-X)) = 0 := by
    rw [aeval_comp, _root_.map_neg, aeval_X, neg_neg, minpoly.aeval]
  have hn := comp_neg_X_eq_zero_iff.not.mpr hm
  exact ⟨h.1.neg, (natDegree_le_of_dvd (minpoly.dvd ℚ (-x) ha) hn).trans
    (by rw [natDegree_comp_neg_X]; exact h.2)⟩

section Main
open IntermediateField
variable {T : Type} [Fintype T] [DecidableEq T]
  {D E : Intervals T} {L : IntermediateField ℚ ℝ} {r : ℝ}

theorem K_mem {x y : T → ℝ} (hx : ∀ i, x i ∈ L) (hy : ∀ i, y i ∈ L) :
    bil (K T) x y ∈ L := by
  rw [K_formula]
  exact sub_mem
    (mul_mem (L.natCast_mem _) (sum_mem fun i _ => mul_mem (hx i) (hy i)))
    (mul_mem (sum_mem fun i _ => hx i) (sum_mem fun i _ => hy i))

theorem AttainedIn.square_mem (ha : AttainedIn D E r L) : r ^ 2 ∈ L := by
  obtain ⟨x, y, hx, hy, rfl, h1, h2⟩ := ha
  rw [pearson, ratio_sq hx.scatter hy.scatter]
  exact mul_mem (div_mem (K_mem h1 h2) (K_mem h1 h1))
    (div_mem (K_mem h1 h2) (K_mem h2 h2))

/-- These conclusions apply to each endpoint separately, including a singleton range. -/
structure EndpointFacts (D E : Intervals T) (r : ℝ) : Prop where
  square : DegreeAtMost (r ^ 2) 3
  signed : DegreeAtMost (r * |r|) 3
  degree : DegreeAtMost r 6
  field_degree : Module.finrank ℚ ℚ⟮r ^ 2⟯ ≤ 3
  signed_mem : r * |r| ∈ ℚ⟮r ^ 2⟯
  witness : AttainedIn D E r ℚ⟮r ^ 2⟯
  field_iff : ∀ L : IntermediateField ℚ ℝ, AttainedIn D E r L ↔ r ^ 2 ∈ L
  four : 4 ≤ (minpoly ℚ r).natDegree → 5 ≤ Fintype.card T ∧ 2 ≤ movableCount D E
  six : 6 ≤ (minpoly ℚ r).natDegree → 7 ≤ Fintype.card T ∧ 4 ≤ movableCount D E

theorem endpoint (hm : IsLeast (values D E) r ∨ IsGreatest (values D E) r) :
    EndpointFacts D E r := by
  have h := hm.elim least_bound greatest_bound
  obtain ⟨hs, hd, h4, h6⟩ := h.summary
  have hw (L : IntermediateField ℚ ℝ) (hr : r ^ 2 ∈ L) : AttainedIn D E r L :=
    hm.elim (fun h => least_witness h hr) (fun h => greatest_witness h hr)
  have ht := mem_adjoin_simple_self ℚ (r ^ 2)
  refine ⟨hs, ?_, hd, (adjoin.finrank hs.1).le.trans hs.2, ?_, hw _ ht,
    fun L => ⟨AttainedIn.square_mem, hw L⟩, h4, h6⟩
  · rcases le_total 0 r with hp | hn
    · rw [abs_of_nonneg hp, ← sq]; exact hs
    · rw [abs_of_nonpos hn, mul_neg, ← sq]; exact hs.neg
  · rcases le_total 0 r with hp | hn
    · rw [abs_of_nonneg hp, ← sq]; exact ht
    · rw [abs_of_nonpos hn, mul_neg, ← sq]; exact neg_mem ht

/-- Every row is a closed rational rectangle, including points and segments. Each
column must have two different fixed coordinates. There is no restriction on the
number of rows or on the multiplicity of the relevant eigenvalue. -/
theorem individual_rectangles (D E : Intervals T) :
    ∃ a b : ℝ, a ≤ b ∧ values D E = Set.Icc a b ∧
      EndpointFacts D E a ∧ EndpointFacts D E b := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := endpoints D E
  exact ⟨a, b, ha.2 hb.1, interval_values ha hb, endpoint (Or.inl ha), endpoint (Or.inr hb)⟩

end Main

#print axioms individual_rectangles
#print axioms endpoint
#print axioms Local.certificate
#print axioms Stationary.degree
#print axioms Dominates.size
#print axioms pearson_eq

end PearsonFace
