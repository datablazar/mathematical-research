import Envelope
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Exact tilings of the unit cube. Each mesh has n i + 1 cells in
coordinate i. The test family need only allow affine copies on these
cells and have continuous members. No estimate of a test integral is
assumed. Integer dilation weights provide such meshes in the article. -/
open MeasureTheory Set
noncomputable section
namespace Reduction.Grid
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def cube (κ : Type*) : Set (κ → ℝ) := univ.pi fun _ => Ico 0 1

def law (κ : Type*) [Fintype κ] : Measure (κ → ℝ) :=
  volume.restrict (cube κ)

instance probability : IsProbabilityMeasure (law κ) := by
  constructor
  simp only [law,Measure.restrict_apply_univ,cube,Real.volume_pi_Ico]
  simp

omit [DecidableEq κ] in
private theorem mCube : MeasurableSet (cube κ) :=
  MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ico)

omit [Fintype κ] [DecidableEq κ] in
private theorem inBox : cube κ ⊆ Icc 0 1 := by
  intro x hx
  exact ⟨fun i => (mem_univ_pi.mp hx i).1, fun i => (mem_univ_pi.mp hx i).2.le⟩

abbrev Keys (n : κ → ℕ) := ∀ i, Fin (n i + 1)

def cell (n : κ → ℕ) (a : Keys n) (x : κ → ℝ) : κ → ℝ :=
  fun i => ((a i).val + x i) / ((n i : ℝ) + 1)

def tile (n : κ → ℕ) (a : Keys n) : Set (κ → ℝ) :=
  {x | ∀ i, (a i).val ≤ x i * ((n i : ℝ)+1) ∧
    x i * ((n i : ℝ)+1) < (a i).val + 1}

omit [Fintype κ] [DecidableEq κ] in
private theorem cell_image (n : κ → ℕ) (a : Keys n) : cell n a '' cube κ = tile n a := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    have h := mem_univ_pi.mp hx i
    rw [cell,div_mul_cancel₀ _ (by positivity)]
    exact ⟨le_add_of_nonneg_right h.1,add_lt_add_right h.2 _⟩
  intro hy
  refine ⟨fun i => y i * ((n i : ℝ)+1) - (a i).val,mem_univ_pi.mpr ?_,?_⟩
  · intro i
    exact ⟨sub_nonneg.mpr (hy i).1,sub_lt_iff_lt_add'.mpr (hy i).2⟩
  ext i
  rw [cell,add_sub_cancel,mul_div_cancel_right₀ _ (by positivity)]

omit [Fintype κ] [DecidableEq κ] in
private theorem inside (n : κ → ℕ) (a : Keys n) : tile n a ⊆ cube κ := by
  intro x hx
  apply mem_univ_pi.mpr
  intro i
  have h : 0 < (n i : ℝ)+1 := by positivity
  have le : ((a i).val:ℝ) + 1 ≤ (n i : ℝ) + 1 := by
    gcongr
    exact Nat.le_of_lt_succ (a i).isLt
  exact ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hx i).1) h,
    (mul_lt_mul_iff_left₀ h).mp (by rw [one_mul]; exact (hx i).2.trans_le le)⟩

omit [Fintype κ] [DecidableEq κ] in
theorem cover (n : κ → ℕ) : (⋃ a, tile n a) = cube κ := by
  refine Subset.antisymm (iUnion_subset (inside n)) ?_
  intro x hx
  have h := mem_univ_pi.mp hx
  let y := fun i => x i * ((n i : ℝ)+1)
  have hy (i) : 0 ≤ y i := mul_nonneg (h i).1 (by positivity)
  have lt (i) : ⌊y i⌋₊ < n i + 1 := by
    rw [Nat.floor_lt (hy i),Nat.cast_add_one]
    exact mul_lt_of_lt_one_left (by positivity) (h i).2
  exact mem_iUnion.mpr ⟨fun i => ⟨_,lt i⟩,fun i =>
    ⟨Nat.floor_le (hy i), Nat.lt_floor_add_one (y i)⟩⟩

omit [Fintype κ] [DecidableEq κ] in
theorem distinct (n : κ → ℕ) : Pairwise (Function.onFun Disjoint (tile n)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro y ha hb
  apply hab
  ext i
  have pos := (Nat.cast_nonneg _).trans (ha i).1
  exact ((Nat.floor_eq_iff pos).mpr (ha i)).symm.trans ((Nat.floor_eq_iff pos).mpr (hb i))

omit [DecidableEq κ] in
private theorem measurable (n : κ → ℕ) (a : Keys n) : MeasurableSet (tile n a) := by
  unfold tile
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have meas : Measurable (fun x : κ → ℝ => x i * ((n i : ℝ)+1)) := by fun_prop
  exact (measurableSet_le (measurable_const (a := ((a i).val:ℝ))) meas).inter
    (measurableSet_lt meas measurable_const)

def scale (n : κ → ℕ) : (κ → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun i => ((n i : ℝ) + 1)⁻¹ •
    (ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ)

omit [Fintype κ] [DecidableEq κ] in
private theorem affine (n : κ → ℕ) (a : Keys n) (x : κ → ℝ) :
    HasFDerivAt (cell n a) (scale n) x := by
  have eq : cell n a = fun y => cell n a 0 + scale n y := by
    ext y i
    simp only [cell,Pi.add_apply,Pi.zero_apply,add_zero,scale,ContinuousLinearMap.pi_apply]
    rw [add_div,div_eq_inv_mul (y i)]
    rfl
  rw [eq]
  exact (scale n).hasFDerivAt.const_add _

omit [Fintype κ] [DecidableEq κ] in
private theorem inj (n : κ → ℕ) (a : Keys n) : Function.Injective (cell n a) := by
  intro x y h
  ext i
  have eq := congrFun h i
  simp only [cell,div_left_inj₀ (show (n i:ℝ)+1 ≠ 0 by positivity)] at eq
  exact add_left_cancel eq

def mass (n : κ → ℕ) : ℝ := |(scale n).det|

theorem decompose (n : κ → ℕ) (F : (κ → ℝ) → ℝ) (hf : Integrable F (law κ)) :
    (∫ x, F x ∂law κ) = ∑ a, mass n * ∫ y, F (cell n a y) ∂law κ := by
  have parts := integral_iUnion_fintype (s:=tile n) (measurable n)
    (distinct n) (fun a => IntegrableOn.mono_set hf (inside n a))
  rw [cover] at parts
  refine parts.trans (Finset.sum_congr rfl ?_)
  intro a _
  have change := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s:=cube κ) (f:=cell n a) (f':=fun _ => scale n)
    mCube (fun x _ => (affine n a x).hasFDerivWithinAt) (inj n a).injOn F
  rw [cell_image] at change
  simp only [smul_eq_mul,integral_const_mul] at change
  exact change

theorem masses (n : κ → ℕ) : ∑ _ : Keys n, mass n = 1 := by
  have h := decompose n (fun _ => (1:ℝ)) (integrable_const _)
  simpa only [integral_const,probReal_univ,one_smul,mul_one] using h.symm

variable {E : Type*} [NormedAddCommGroup E]

/-- On arbitrarily fine rectangular grids, copies of independent tests
can be added to g cell by cell to produce one admissible test. -/
def Paste (T : Set ((κ → ℝ) → E)) (g : (κ → ℝ) → E) : Prop :=
  ∀ b : ℕ, ∃ n : κ → ℕ, (∀ i, b ≤ n i) ∧
    ∀ u : Keys n → T, ∃ v : T, ∀ a x, x ∈ cube κ →
      v.val (cell n a x) = g (cell n a x) + (u a).val x

omit [DecidableEq κ] in
private theorem small {g : (κ → ℝ) → E} (hg : Continuous g) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, ∀ n : κ → ℕ, (∀ i, b ≤ n i) → ∀ a x, x ∈ cube κ →
      ‖g (cell n a x) - g (cell n a 0)‖ ≤ ε := by
  have uc : UniformContinuousOn g (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp uc ε he
  obtain ⟨b,hb⟩ := exists_nat_gt (1/δ)
  refine ⟨b,?_⟩
  intro n hn a x hx
  have inside' (y) (hy : y ∈ cube κ) : cell n a y ∈ Icc 0 1 := by
    apply inBox
    exact inside n a (cell_image n a ▸ (show cell n a y ∈ cell n a '' cube κ from
      mem_image_of_mem _ hy))
  rw [← dist_eq_norm]
  apply le_of_lt
  apply hu _ (inside' x hx) _ (inside' _ (mem_univ_pi.mpr fun _ => ⟨le_rfl,zero_lt_one⟩))
  rw [dist_eq_norm]
  have pos : 0 < (b:ℝ)+1 := by positivity
  have approx : 1 / ((b:ℝ)+1) < δ :=
    (div_lt_iff₀ pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp (by linarith))
  apply lt_of_le_of_lt _ approx
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have h := mem_univ_pi.mp hx i
  simp only [cell,Pi.sub_apply,add_zero,← sub_div,add_sub_cancel_left,
    Real.norm_eq_abs,abs_of_nonneg (div_nonneg h.1 (by positivity : 0 ≤ (n i:ℝ) + 1))]
  exact div_le_div₀ zero_le_one h.2.le pos (by gcongr; exact hn i)

omit [DecidableEq κ] in
private theorem integ {f : (κ → ℝ) → ℝ} (h : Continuous f) :
    Integrable f (law κ) :=
  (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set inBox

theorem estimate (n : κ → ℕ) (g : (κ → ℝ) → E) (hg : Continuous g)
    (u : Keys n → (κ → ℝ) → E) (hu : ∀ a, Continuous (u a))
    {ε K : ℝ} (he : 0 < ε) (hk : 0 ≤ K) {F : E → ℝ} (hf : LipBound F K)
    (approx : ∀ a x, x ∈ cube κ → ‖g (cell n a x) - u a x‖ ≤ ε) :
    |(∫ x, F (g x) ∂law κ) - ∑ a, mass n * ∫ x, F (u a x) ∂law κ| ≤ ε * (K + |F 0|) := by
  have lip : LipschitzWith ⟨K,hk⟩ F := LipschitzWith.of_dist_le_mul (by
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact hf x y)
  have H := lip.continuous
  have H1 : Continuous (fun x => F (g x)) := H.comp hg
  have each (a : Keys n) :
      |(∫ x, F (g (cell n a x)) ∂law κ) - ∫ x, F (u a x) ∂law κ| ≤ K * ε := by
    have C : Continuous (cell n a) := continuous_iff_continuousAt.mpr fun x =>
      (affine n a x).continuousAt
    have i1 : Integrable (fun x => F (g (cell n a x))) (law κ) := integ (H1.comp C)
    have i2 : Integrable (fun x => F (u a x)) (law κ) := integ (H.comp (hu a))
    rw [← integral_sub i1 i2,← Real.norm_eq_abs]
    have bound : ∀ᵐ x ∂law κ, ‖F (g (cell n a x)) - F (u a x)‖ ≤ K * ε := by
      filter_upwards [show ∀ᵐ x ∂law κ, x ∈ cube κ from ae_restrict_mem mCube] with x hx
      rw [Real.norm_eq_abs]
      exact (hf _ _).trans (mul_le_mul_of_nonneg_left (approx a x hx) hk)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const bound
  rw [decompose n _ (integ H1),← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Keys n, mass n * (K*ε) := by
      apply Finset.sum_le_sum
      intro a _
      have nonneg : 0 ≤ mass n := abs_nonneg _
      rw [← mul_sub,abs_mul,abs_of_nonneg nonneg]
      exact mul_le_mul_of_nonneg_left (each a) nonneg
    _ ≤ _ := by
      rw [← Finset.sum_mul,masses,one_mul,mul_comm K ε]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) he.le

theorem boxes {T : Set ((κ → ℝ) → E)} (ht : ∀ f ∈ T, Continuous f)
    {g : (κ → ℝ) → E} (hg : g ∈ T) (hp : Paste T g) {K : ℝ} (hk : 0 ≤ K) :
    BoxApproximation (law κ) T K g := by
  intro ε he
  obtain ⟨b,hs⟩ := small (ht g hg) he
  obtain ⟨n,hn,add⟩ := hp b
  let e := Fintype.equivFin (Keys n)
  let a := fun i => g (cell n (e.symm i) 0)
  have m : ∑ _ : Fin (Fintype.card (Keys n)), mass n = 1 :=
    (e.symm.sum_comp (fun _ => mass n)).trans (masses n)
  refine ⟨Fintype.card (Keys n),a,fun _ => mass n,fun _ => abs_nonneg _,m.le,?_,?_⟩
  · intro u
    obtain ⟨v,hv⟩ := add (fun i => u (e i))
    refine ⟨v,?_⟩
    intro F hf
    rw [← e.sum_comp (fun i => mass n * ∫ x, F (a i + (u i).val x) ∂law κ)]
    simp only [a,Equiv.symm_apply_apply]
    refine estimate n v.val (ht _ v.property) (fun i x => g (cell n i 0) + (u (e i)).val x)
      (fun i => continuous_const.add (ht _ (u (e i)).property)) he hk hf ?_
    intro i x hx
    rw [hv i x hx,add_sub_add_right_eq_sub]
    exact hs n hn i x hx
  intro F hf
  rw [← e.sum_comp (fun i => mass n * F (a i))]
  have frozen := estimate n g (ht _ hg) (fun i _ => g (cell n i 0))
    (fun _ => continuous_const) he hk hf (hs n hn)
  simpa only [a,Equiv.symm_apply_apply,integral_const,probReal_univ,one_smul] using frozen

/-- Insert one test into a single cell, zero elsewhere. -/
def copy (n : κ → ℕ) (a : Keys n) (u : (κ → ℝ) → E) (x : κ → ℝ) : E :=
  (tile n a).indicator (fun y => u fun i => y i * ((n i:ℝ)+1) - (a i).val) x

omit [Fintype κ] [DecidableEq κ] in
theorem copy_cell (n : κ → ℕ) (a : Keys n) (u : (κ → ℝ) → E) (x : κ → ℝ)
    (hx : x ∈ cube κ) : copy n a u (cell n a x) = u x := by
  have he : cell n a x ∈ tile n a := by rw [← cell_image]; exact mem_image_of_mem _ hx
  rw [copy,indicator_of_mem he]
  congr 1
  ext i
  rw [cell,div_mul_cancel₀ _ (by positivity),add_sub_cancel_left]

/-- The grid with side lengths (b+1)^(-w i), with integer exponents. -/
def mesh (w : κ → ℕ) (b : ℕ) (i : κ) : ℕ := (b+1)^(w i) - 1

omit [Fintype κ] [DecidableEq κ] in
theorem mesh_spec (w : κ → ℕ) (b : ℕ) (i : κ) :
    mesh w b i + 1 = (b+1)^(w i) := by
  exact Nat.sub_add_cancel (one_le_pow₀ (by omega))

theorem paste_of_copy {T : Set ((κ → ℝ) → E)} (zero : (0 : (κ → ℝ) → E) ∈ T)
    (add : ∀ u ∈ T, ∀ v ∈ T, u + v ∈ T) (w : κ → ℕ) (hw : ∀ i, 0 < w i)
    (lift : ∀ b a u, u ∈ T → copy (mesh w b) a u ∈ T)
    {g : (κ → ℝ) → E} (hg : g ∈ T) : Paste T g := by
  intro b
  let n := mesh w b
  have big (i) : b ≤ n i := by
    have h : b + 1 ≤ n i + 1 := by
      rw [show n = mesh w b from rfl,mesh_spec]
      exact le_self_pow₀ (by omega) (hw i).ne'
    omega
  refine ⟨n,big,?_⟩
  intro u
  let f := fun i => copy n i (u i).val
  have closed (s : Finset (Keys n)) : ∑ i ∈ s, f i ∈ T := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using zero
    | @insert i s h ih =>
      rw [Finset.sum_insert h]
      exact add _ (lift b i _ (u i).property) _ ih
  refine ⟨⟨g + ∑ i, f i,add _ hg _ (closed Finset.univ)⟩,?_⟩
  intro a x hx
  have he : cell n a x ∈ tile n a := by rw [← cell_image]; exact mem_image_of_mem _ hx
  simp only [Pi.add_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single a]
  · exact congrArg (_ + ·) (copy_cell n a _ x hx)
  · intro i _ hi
    have out : cell n a x ∉ tile n i := disjoint_left.mp (distinct n hi.symm) he
    exact indicator_of_notMem out _
  · simp

theorem from_copies {T : Set ((κ → ℝ) → E)} (ht : ∀ f ∈ T, Continuous f)
    (zero : (0 : (κ → ℝ) → E) ∈ T) (add : ∀ u ∈ T, ∀ v ∈ T, u + v ∈ T)
    (w : κ → ℕ) (hw : ∀ i, 0 < w i)
    (lift : ∀ b a u, u ∈ T → copy (mesh w b) a u ∈ T)
    {K : ℝ} (hk : 0 ≤ K) (g : T) : BoxApproximation (law κ) T K g.val :=
  boxes ht g.property (paste_of_copy zero add w hw lift g.property) hk

end Reduction.Grid
