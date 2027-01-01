import Minors
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-! Section 5. A full-rank active subsystem furnishes a candidate solution.
Signs of the selected determinant and the bordered determinants decide
whether that candidate satisfies all the rows. This step does not presume
that a nonempty system always has a full-rank active subsystem. -/

open Polynomial Matrix
noncomputable section
namespace Division.Minors

variable {ι n : Type*}

/-- Select the active rows, append the row to be checked, and put the
right-hand side in the extra column. -/
def bordered {R : Type*} (A : Matrix ι n R) (b : ι → R) (σ : n → ι) (i : ι) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) R :=
  fromBlocks (A.submatrix σ id) (replicateCol Unit (b ∘ σ))
    (replicateRow Unit (A i)) (Matrix.of fun _ _ => b i)

variable [Fintype n] [DecidableEq n]

/-- Subtract the linear combination with coefficients x from the final
column. The selected entries vanish and the last entry is the slack. -/
theorem bordered_slack (A : Matrix ι n ℝ) (b : ι → ℝ) (σ : n → ι)
    {x : n → ℝ} (active : ∀ j, A (σ j) ⬝ᵥ x = b (σ j)) (i : ι) :
    (bordered A b σ i).det = (A.submatrix σ id).det * (b i - A i ⬝ᵥ x) := by
  let U := fromBlocks (1 : Matrix n n ℝ) (-(replicateCol Unit x))
    (0 : Matrix Unit n ℝ) (1 : Matrix Unit Unit ℝ)
  have unit : U.det = 1 := by
    unfold U
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  have eq : (A.submatrix σ id) *ᵥ x = b ∘ σ := funext active
  calc
    _ = ((bordered A b σ i) * U).det := by rw [det_mul,unit,mul_one]
    _ = _ := by
      unfold bordered U
      rw [fromBlocks_multiply, Matrix.mul_neg, ← replicateCol_mulVec, eq,
          Matrix.mul_neg, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one,
          Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, neg_add_cancel,
          det_fromBlocks_zero₁₂, det_unique (n := Unit), Matrix.add_apply, Matrix.neg_apply,
          replicateRow_mul_replicateCol_apply, Matrix.of_apply, sub_eq_neg_add]

variable (A : Matrix ι n ℚ[X]) (b : ι → ℚ[X])

theorem bordered_degree (ha : ∀ i j, (A i j).natDegree ≤ 1) (hb : ∀ i, (b i).natDegree = 0)
    (σ : n → ι) (i : ι) :
    (bordered A b σ i).det.natDegree ≤ Fintype.card n := by
  let cols : Finset (n ⊕ Unit) := Finset.univ.erase (Sum.inr ())
  apply determinant_degree (d := Fintype.card n + 1) _ cols
  · simp [cols,Fintype.card_sum]
  · rintro (j|j) (k|⟨⟩) mem
    · exact ha (σ j) k
    · simp [cols] at mem
    · exact ha i k
    · simp [cols] at mem
  · rintro (j|j) (k|⟨⟩) out
    · simp [cols] at out
    · exact hb (σ j)
    · simp [cols] at out
    · exact hb i

private theorem eval_selected (σ : n → ι) (t : ℝ) :
    aeval t (A.submatrix σ id).det = ((A.map (aeval t)).submatrix σ id).det := by
  rw [AlgHom.map_det]
  rfl

private theorem eval_bordered (σ : n → ι) (i : ι) (t : ℝ) :
    aeval t (bordered A b σ i).det =
      (bordered (A.map (aeval t)) (fun j => aeval t (b j)) σ i).det := by
  rw [AlgHom.map_det]
  change ((bordered A b σ i).map (aeval t)).det = _
  unfold bordered
  rw [fromBlocks_map]
  rfl

private theorem nonzero_of_sign {s t : ℝ} (hs : s ≠ 0) (h : Real.sign s = Real.sign t) :
    t ≠ 0 := by
  intro e
  exact hs (Real.sign_eq_zero_iff.mp (h.trans (Real.sign_eq_zero_iff.mpr e)))

-- Track the sign of the base determinant, including a negative one.
private theorem slack_nonneg {s t u v : ℝ} (hs : s ≠ 0) (h : Real.sign s = Real.sign t)
    (eq : Real.sign (s*u) = Real.sign (t*v)) (hu : 0 ≤ u) : 0 ≤ v := by
  have ht := nonzero_of_sign hs h
  rcases hu.eq_or_lt with hz|hp
  · rw [← hz,mul_zero,Real.sign_zero] at eq
    exact ((mul_eq_zero.mp (Real.sign_eq_zero_iff.mp eq.symm)).resolve_left ht).ge
  have same : Real.sign (s*u) = Real.sign s := by
    rcases lt_or_gt_of_ne hs with neg|pos
    · rw [Real.sign_of_neg neg, Real.sign_of_neg (mul_neg_of_neg_of_pos neg hp)]
    rw [Real.sign_of_pos pos, Real.sign_of_pos (mul_pos pos hp)]
  have prod := Real.sign_mul_nonneg (t*v)
  rw [← eq,same,h,← mul_assoc] at prod
  exact (mul_nonneg_iff_of_pos_left (Real.sign_mul_pos_of_ne_zero t ht)).mp prod

/-- Transfer a feasible point with a nonsingular active subsystem to a
second system with the same signs for this subsystem. This uses Cramer's
rule only at a nonzero determinant. -/
theorem transfer_active {M N : Matrix ι n ℝ} {u v : ι → ℝ} (σ : n → ι)
    (hd : Real.sign (M.submatrix σ id).det = Real.sign (N.submatrix σ id).det)
    (hb : ∀ i, Real.sign (bordered M u σ i).det = Real.sign (bordered N v σ i).det)
    {x : n → ℝ} (feas : ∀ i, M i ⬝ᵥ x ≤ u i)
    (nz : (M.submatrix σ id).det ≠ 0) (act : ∀ j, M (σ j) ⬝ᵥ x = u (σ j)) :
    ∃ y : n → ℝ, (∀ i, N i ⬝ᵥ y ≤ v i) ∧ (N.submatrix σ id).det ≠ 0 ∧
      ∀ j, N (σ j) ⬝ᵥ y = v (σ j) := by
  let S := N.submatrix σ id
  have ns : S.det ≠ 0 := nonzero_of_sign nz hd
  let y := S.det⁻¹ • S.cramer (v ∘ σ)
  have solve : S *ᵥ y = v ∘ σ := by
    unfold y
    rw [mulVec_smul, mulVec_cramer, inv_smul_smul₀ ns]
  have act' (j : n) : N (σ j) ⬝ᵥ y = v (σ j) := congrFun solve j
  refine ⟨y,?_,ns,act'⟩
  intro i
  have eq := hb i
  rw [bordered_slack M u σ act i, bordered_slack N v σ act' i] at eq
  exact sub_nonneg.mp (slack_nonneg nz hd eq (sub_nonneg.mpr (feas i)))

/-- All choices of rows are finite. Repetitions and singular subsystems
are allowed among the tests and cannot supply a nonsingular witness. -/
theorem cramer_signs [Fintype ι] (ha : ∀ i j, (A i j).natDegree ≤ 1)
    (hb : ∀ i, (b i).natDegree = 0) :
    ∃ P : Finset ℚ[X], (∀ p ∈ P, p.natDegree ≤ Fintype.card n) ∧
      SignDetermined {t : ℝ | ∃ x : n → ℝ,
        (∀ i, (A.map (aeval t)) i ⬝ᵥ x ≤ aeval t (b i)) ∧
        ∃ σ : n → ι, ((A.map (aeval t)).submatrix σ id).det ≠ 0 ∧
          ∀ j, (A.map (aeval t)) (σ j) ⬝ᵥ x = aeval t (b (σ j))} P := by
  classical
  let P := Finset.univ.biUnion fun σ : n → ι =>
    insert (A.submatrix σ id).det (Finset.univ.image fun i => (bordered A b σ i).det)
  refine ⟨P,?_,?_⟩
  · intro p hp
    obtain ⟨σ,_,h⟩ := Finset.mem_biUnion.mp hp
    rcases Finset.mem_insert.mp h with eq|h
    · rw [eq]
      apply determinant_degree (d := Fintype.card n + 1) _ Finset.univ
      · simp
      · exact fun j k _ => ha (σ j) k
      · exact fun j k out => (out (Finset.mem_univ k)).elim
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact bordered_degree A b ha hb σ i
  have ds (σ : n → ι) : (A.submatrix σ id).det ∈ P :=
    Finset.mem_biUnion.mpr ⟨σ,Finset.mem_univ _,Finset.mem_insert_self ..⟩
  have bs (σ : n → ι) (i : ι) : (bordered A b σ i).det ∈ P :=
    Finset.mem_biUnion.mpr ⟨σ,Finset.mem_univ _,Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  intro s t signs
  have hd (σ : n → ι) := signs _ (ds σ)
  have he (σ : n → ι) (i : ι) := signs _ (bs σ i)
  simp only [eval_selected] at hd
  simp only [eval_bordered] at he
  constructor
  · rintro ⟨x,hx,σ,nz,act⟩
    obtain ⟨y,hy,ny,ay⟩ := transfer_active σ (hd σ) (he σ) hx nz act
    exact ⟨y,hy,σ,ny,ay⟩
  rintro ⟨x,hx,σ,nz,act⟩
  obtain ⟨y,hy,ny,ay⟩ := transfer_active σ (hd σ).symm (fun i => (he σ i).symm) hx nz act
  exact ⟨y,hy,σ,ny,ay⟩

end Division.Minors
