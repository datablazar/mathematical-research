import Jets
import Tiling
import Mathlib.Tactic.FieldSimp

/-! Affine copies of compactly supported smooth functions on the open
unit cube. Each derivative is an actual iterated coordinate derivative.
Exponents may vary by component, but must agree within each component. -/
open Set MeasureTheory
open scoped ContDiff
noncomputable section
namespace Reduction.Jets
open Grid
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {ι J : Type*} {f g : (κ → ℝ) → ℝ}

def zoom (n : κ → ℕ) (a : Keys n) (x : κ → ℝ) : κ → ℝ :=
  fun i => x i * ((n i : ℝ)+1) - (a i).val

def stretch (n : κ → ℕ) : (κ → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun i => ((n i : ℝ)+1) •
    (ContinuousLinearMap.proj i : (κ → ℝ) →L[ℝ] ℝ)

omit [Fintype κ] [DecidableEq κ] in
private theorem zoom_affine (n : κ → ℕ) (a : Keys n) :
    zoom n a = fun x => stretch n x - fun i => ((a i).val:ℝ) := by
  ext x i
  rw [zoom,mul_comm]
  rfl

omit [DecidableEq κ] in
private theorem zoom_smooth (n : κ → ℕ) (a : Keys n) : ContDiff ℝ ∞ (zoom n a) := by
  rw [zoom_affine]
  exact (stretch n).contDiff.sub contDiff_const

omit [Fintype κ] [DecidableEq κ] in
private theorem zoom_inverse (n : κ → ℕ) (a : Keys n) (x : κ → ℝ) :
    cell n a (zoom n a x) = x := by
  ext i
  rw [cell,zoom,add_sub_cancel,mul_div_cancel_right₀ _ (by positivity)]

omit [DecidableEq κ] in
private theorem zoom_test (n : κ → ℕ) (a : Keys n)
    (hf : smoothTest f) : smoothTest (f ∘ zoom n a) := by
  have c : Continuous (cell n a) := by unfold cell; fun_prop
  have h : IsCompact (cell n a '' tsupport f) := hf.2.1.isCompact.image c
  have sub : tsupport (f ∘ zoom n a) ⊆ cell n a '' tsupport f := by
    apply closure_minimal _ h.isClosed
    intro x hx
    exact ⟨zoom n a x,subset_tsupport f hx,zoom_inverse n a x⟩
  refine ⟨hf.1.comp (zoom_smooth n a),h.of_isClosed_subset (isClosed_tsupport _) sub,?_⟩
  apply sub.trans
  rintro _ ⟨y,hy,rfl⟩
  apply mem_univ_pi.mpr
  intro i
  have hi := mem_univ_pi.mp (hf.2.2 hy) i
  have pos : 0 < (n i : ℝ)+1 := by positivity
  have le : ((a i).val:ℝ) ≤ (n i:ℝ) := by exact_mod_cast (Nat.le_of_lt_succ (a i).isLt)
  rw [cell]
  exact ⟨div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hi.1) pos,
    (div_lt_one pos).mpr (add_lt_add_of_le_of_lt le hi.2)⟩

theorem part_zoom (n : κ → ℕ) (a : Keys n) (i : κ) (hf : ContDiff ℝ ∞ f) :
    part i (f ∘ zoom n a) = fun x => ((n i:ℝ)+1) * part i f (zoom n a x) := by
  ext x
  have der : HasFDerivAt (zoom n a) (stretch n) x := by
    rw [zoom_affine]
    exact (stretch n).hasFDerivAt.sub_const _
  have dir : stretch n (Pi.single i 1) = ((n i:ℝ)+1) • (Pi.single i (1:ℝ) : κ → ℝ) := by
    ext j
    change ((n j:ℝ)+1) * ((Pi.single i (1:ℝ) : κ → ℝ) j) = ((n i:ℝ)+1) * ((Pi.single i (1:ℝ) : κ → ℝ) j)
    by_cases h : j=i <;> simp [h]
  rw [part,fderiv_comp x (hf.differentiable (by simp) _) der.differentiableAt,der.fderiv]
  change fderiv ℝ f _ (stretch n _) = _
  rw [dir,map_smul,smul_eq_mul]
  rfl

theorem jet_zoom (w : κ → ℕ) (b : ℕ) (a : Keys (mesh w b)) (l : List κ)
    (hf : ContDiff ℝ ∞ f) :
    jet l (f ∘ zoom (mesh w b) a) =
      fun x => ((b:ℝ)+1) ^ deg w l * jet l f (zoom (mesh w b) a x) := by
  induction l generalizing f with
  | nil => simp [jet,deg,multi,Function.comp_def]
  | cons i l ih =>
    rw [jet,part_zoom _ _ i hf]
    have sm := (smooth_part i hf).comp (zoom_smooth _ a)
    have eq : (mesh w b i : ℝ)+1 = ((b:ℝ)+1)^(w i) := by
      exact_mod_cast mesh_spec w b i
    rw [eq]
    change jet l (fun x => ((b:ℝ)+1)^(w i) * (part i f ∘ zoom (mesh w b) a) x) = _
    rw [jet_const_mul l _ sm,ih (smooth_part i hf)]
    ext x
    rw [jet,deg_cons,pow_add,mul_assoc]

omit [DecidableEq κ] in
theorem test_mul (hf : smoothTest f) (c : ℝ) : smoothTest (fun x => c * f x) :=
  ⟨contDiff_const.mul hf.1,HasCompactSupport.mul_left (f:=fun _ => c) hf.2.1,
    (tsupport_mul_subset_right (f:=fun _ => c)).trans hf.2.2⟩

omit [DecidableEq κ] in
theorem test_add (hf : smoothTest f) (hg : smoothTest g) :
    smoothTest (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,(tsupport_add f g).trans (union_subset hf.2.2 hg.2.2)⟩

variable (l : ι → List κ) (row : ι → J)

theorem continuous_family : ∀ u ∈ family l row, Continuous u := by
  rintro _ ⟨f,hf,rfl⟩
  exact array_cont l row fun r => (hf r).1

theorem zero_family : (0 : (κ → ℝ) → ι → ℝ) ∈ family l row := by
  refine ⟨fun _ => 0,fun _ => test_zero,?_⟩
  ext x i
  simp [array,jet_zero]

theorem add_family : ∀ u ∈ family l row, ∀ v ∈ family l row, u + v ∈ family l row := by
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
  refine ⟨fun r x => f r x + g r x,fun r => test_add (hf r) (hg r),?_⟩
  ext x i
  simp only [Pi.add_apply,array]
  rw [jet_add _ (hf _).1 (hg _).1]

theorem smul_family (s : ℝ) : ∀ u ∈ family l row, s • u ∈ family l row := by
  rintro _ ⟨f,hf,rfl⟩
  refine ⟨fun r x => s * f r x,fun r => test_mul (hf r) s,?_⟩
  ext x i
  simp only [Pi.smul_apply,smul_eq_mul,array]
  rw [jet_const_mul _ s (hf _).1]

/-- D is the weighted derivative degree in each input row. -/
theorem copy_family [Fintype ι] (w : κ → ℕ) (D : J → ℕ) (degree : ∀ i, deg w (l i) = D (row i)) :
    ∀ b a u, u ∈ family l row → copy (mesh w b) a u ∈ family l row := by
  rintro b a _ ⟨f,hf,rfl⟩
  let z := zoom (mesh w b) a
  let c (r) := (((b:ℝ)+1)^D r)⁻¹
  refine ⟨fun r x => c r * (f r ∘ z) x,fun r => test_mul (zoom_test _ _ (hf r)) _,?_⟩
  ext x i
  change copy (mesh w b) a (array l row f) x i =
    jet (l i) (fun y => c (row i) * (f (row i) ∘ z) y) x
  rw [jet_const_mul _ _ (zoom_test _ _ (hf (row i))).1,jet_zoom _ _ _ _ (hf (row i)).1]
  rw [degree i]
  dsimp only [c]
  rw [inv_mul_cancel_left₀ (by positivity)]
  change (tile (mesh w b) a).indicator (fun y => array l row f (z y)) x i =
    array l row f (z x) i
  by_cases h : x ∈ tile (mesh w b) a
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,Pi.zero_apply]
  symm
  by_contra hn
  have inside := (hf (row i)).2.2
    (tsupport_jet (l i) _ (subset_tsupport (jet (l i) (f (row i))) hn))
  apply h
  rw [← zoom_inverse (mesh w b) a x] -- expressed as an image of the open cube
  intro j
  have sub := mem_univ_pi.mp inside j
  rw [cell,div_mul_cancel₀ _ (by positivity)]
  exact ⟨le_add_of_nonneg_right sub.1.le,add_lt_add_right sub.2 _⟩

theorem jet_boxes [Fintype ι] (w : κ → ℕ) (hw : ∀ k, 0 < w k)
    (D : J → ℕ) (degree : ∀ i, deg w (l i) = D (row i))
    {K : ℝ} (hk : 0 ≤ K) (g : family l row) : BoxApproximation (law κ) (family l row) K g.val :=
  from_copies (continuous_family l row) (zero_family l row) (add_family l row)
    w hw (copy_family l row w D degree) hk g

end Reduction.Jets
