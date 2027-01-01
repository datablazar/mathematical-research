import Jets
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Complex-valued test functions on real coordinate space. The two
independent real inputs give the real and imaginary parts, with the
same word of partial derivatives applied to both. -/
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace Reduction.Jets

/-- The real row labelled false is the real part, true the imaginary part. -/
def complexRows (ι : Type*) : ((ι × Bool) → ℝ) ≃ₗ[ℝ] (ι → ℂ) where
  toFun v i := ⟨v (i,false), v (i,true)⟩
  invFun z p := if p.2 then (z p.1).im else (z p.1).re
  left_inv := by
    intro v
    funext p
    rcases p with ⟨i,b⟩
    cases b <;> rfl
  right_inv := by
    intro z
    funext i
    exact Complex.eta _
  map_add' := by
    intro v w
    funext i
    exact Complex.ext rfl rfl
  map_smul' := by
    intro s v
    funext i
    apply Complex.ext <;> simp only [Pi.smul_apply,RingHom.id_apply,Complex.smul_re,Complex.smul_im]

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]

def cPart (i : κ) (f : (κ → ℝ) → ℂ) (x : κ → ℝ) : ℂ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Ordinary iterated real coordinate derivatives of a complex function. -/
def cJet : List κ → ((κ → ℝ) → ℂ) → (κ → ℝ) → ℂ
  | [], f => f
  | i :: l, f => cJet l (cPart i f)

def complexArray (l : ι → List κ) (f : (κ → ℝ) → ℂ) (x : κ → ℝ) (i : ι) : ℂ :=
  cJet (l i) f x

def realRows (f : (κ → ℝ) → ℂ) : Bool → (κ → ℝ) → ℝ
  | false => Complex.reCLM ∘ f
  | true => Complex.imCLM ∘ f

def combineRows (u : Bool → (κ → ℝ) → ℝ) (x : κ → ℝ) : ℂ := ⟨u false x, u true x⟩

variable {f : (κ → ℝ) → ℂ}

theorem smooth_cPart (i : κ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (cPart i f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

/-- Real-linear scalar projections commute with the mixed derivatives. -/
theorem jet_projection (P : ℂ →L[ℝ] ℝ) (l : List κ) (hf : ContDiff ℝ ∞ f) :
    jet l (P ∘ f) = P ∘ cJet l f := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have e : part i (P ∘ f) = P ∘ cPart i f := by
      funext x
      rw [part,(P.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
      rfl
    rw [jet,e,cJet,ih (smooth_cPart i hf)]

theorem complexArray_parts (l : ι → List κ) (hf : ContDiff ℝ ∞ f) (x : κ → ℝ) :
    complexRows ι (array (fun i : ι × Bool => l i.1) Prod.snd (realRows f) x) =
    complexArray l f x := by
  funext i
  exact Complex.ext (congrFun (jet_projection Complex.reCLM (l i) hf) x)
    (congrFun (jet_projection Complex.imCLM (l i) hf) x)

omit [DecidableEq κ] in
theorem realRows_test (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : Bool) :
    ContDiff ℝ ∞ (realRows f r) ∧ HasCompactSupport (realRows f r) := by
  cases r
  · exact ⟨Complex.reCLM.contDiff.comp hf,hc.comp_left (map_zero Complex.reCLM)⟩
  · exact ⟨Complex.imCLM.contDiff.comp hf,hc.comp_left (map_zero Complex.imCLM)⟩

omit [DecidableEq κ] in
theorem combineRows_test {u : Bool → (κ → ℝ) → ℝ}
    (hu : ∀ r, ContDiff ℝ ∞ (u r) ∧ HasCompactSupport (u r)) :
    ContDiff ℝ ∞ (combineRows u) ∧ HasCompactSupport (combineRows u) := by
  constructor
  · exact Complex.equivRealProdCLM.symm.contDiff.comp₂ (hu false).1 (hu true).1
  let re (t : ℝ) : ℂ := t
  let im (t : ℝ) : ℂ := t * Complex.I
  have e : combineRows u = (re ∘ u false) + (im ∘ u true) :=
    funext fun x => Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact ((hu false).2.comp_left (show re 0 = 0 by simp [re])).add
    ((hu true).2.comp_left (show im 0 = 0 by simp [im]))

private theorem smooth_cJet (l : List κ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (cJet l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (smooth_cPart i hf)

omit [Fintype κ] in
private theorem tsupport_cJet (l : List κ) (f : (κ → ℝ) → ℂ) :
    tsupport (cJet l f) ⊆ tsupport f := by
  induction l generalizing f with
  | nil => exact Set.Subset.rfl
  | cons i l ih =>
    have sub : Function.support (cPart i f) ⊆ Function.support (fderiv ℝ f) := by
      intro x h e
      exact h (by rw [cPart,e]; rfl)
    exact (ih (cPart i f)).trans ((closure_mono sub).trans (tsupport_fderiv_subset ℝ))

/-- For a finite array every scalar row, including each coordinate of a
matrix of rows, gives an integrable norm on the full real space. -/
theorem integrable_complex_row [Fintype ι] (l : ι → List κ)
    (B : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => ‖B (complexArray l f x)‖) := by
  have cont : Continuous (complexArray l f) :=
    continuous_pi fun i => (smooth_cJet (l i) hf).continuous
  have compact : HasCompactSupport (complexArray l f) := by
    apply IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra outside
    apply hx
    funext i
    by_contra nz
    exact outside (tsupport_cJet (l i) f (subset_tsupport (cJet (l i) f) nz))
  have c := B.continuous_of_finiteDimensional.comp cont
  exact c.norm.integrable_of_hasCompactSupport
    (compact.comp_left (g:=fun z => ‖B z‖) (by simp))

variable {I : Type*} [Fintype I] {d : ℕ}

/-- Equivalence of L¹ comparison over independent real pairs and over
complex test functions. No restriction on the coefficients of A and b. -/
theorem complex_rows_iff (l : ι → List (Fin (d+1)))
    (A : (ι → ℂ) →ₗ[ℂ] (I → ℂ)) (b : (ι → ℂ) →ₗ[ℂ] ℂ) (C : ℝ) :
    (∀ u : Bool → (Fin (d+1) → ℝ) → ℝ,
      (∀ r, ContDiff ℝ ∞ (u r) ∧ HasCompactSupport (u r)) →
      (∫ x, ‖b (complexRows ι (array (fun i : ι × Bool => l i.1) Prod.snd u x))‖) ≤
        C * ∑ j, ∫ x, ‖A (complexRows ι (array (fun i : ι × Bool => l i.1) Prod.snd u x)) j‖) ↔
    (∀ f : (Fin (d+1) → ℝ) → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ x, ‖b (complexArray l f x)‖) ≤ C * ∑ j, ∫ x, ‖A (complexArray l f x) j‖) := by
  constructor
  · intro real f hf hc
    simpa only [complexArray_parts l hf] using real (realRows f) (realRows_test hf hc)
  intro cmplx u hu
  have e : realRows (combineRows u) = u := by
    funext r
    cases r <;> rfl
  obtain ⟨hf,hc⟩ := combineRows_test hu
  simpa only [← complexArray_parts l hf,e] using cmplx (combineRows u) hf hc

end Reduction.Jets
#print axioms Reduction.Jets.complexArray_parts
#print axioms Reduction.Jets.integrable_complex_row
#print axioms Reduction.Jets.complex_rows_iff
