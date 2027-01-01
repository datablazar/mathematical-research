import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! Ordinary mixed partial derivatives at an ordered list of coordinate
directions. The corresponding multi-index is the list of multiplicities. -/
open Set
open scoped ContDiff
noncomputable section
namespace Reduction.Jets
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def part (i : κ) (f : (κ → ℝ) → ℝ) (x : κ → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def jet : List κ → ((κ → ℝ) → ℝ) → (κ → ℝ) → ℝ
  | [], f => f
  | i :: l, f => jet l (part i f)

def multi (l : List κ) (i : κ) : ℕ := l.count i

def deg (w : κ → ℕ) (l : List κ) : ℕ := ∑ i, w i * multi l i

def smoothTest (f : (κ → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ univ.pi fun _ => Ioo 0 1

variable {f g : (κ → ℝ) → ℝ}

theorem smooth_part (i : κ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (part i f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const

omit [Fintype κ] in
theorem support_part (i : κ) :
    Function.support (part i f) ⊆ Function.support (fderiv ℝ f) := by
  intro x h e
  exact h (by rw [part,e]; rfl)

omit [Fintype κ] in
theorem compact_part (i : κ) (hf : HasCompactSupport f) : HasCompactSupport (part i f) :=
  (hf.fderiv ℝ).mono (support_part i)

theorem smooth_jet (l : List κ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (jet l f) := by
  induction l generalizing f with
  | nil => exact hf
  | cons i l ih => exact ih (smooth_part i hf)

theorem jet_add (l : List κ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    jet l (fun x => f x + g x) = fun x => jet l f x + jet l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons i l ih =>
    have he : part i (fun x => f x + g x) = fun x => part i f x + part i g x := by
      ext x
      rw [part, fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
      rfl
    rw [jet,he,ih (smooth_part i hf) (smooth_part i hg)]
    rfl

theorem jet_const_mul (l : List κ) (c : ℝ) (hf : ContDiff ℝ ∞ f) :
    jet l (fun x => c * f x) = fun x => c * jet l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    have he : part i (fun x => c * f x) = fun x => c * part i f x := by
      ext x
      rw [part, fderiv_const_mul (hf.differentiable (by simp) x)]
      rfl
    rw [jet,he,ih (smooth_part i hf)]
    rfl

theorem deg_cons (w : κ → ℕ) (i : κ) (l : List κ) : deg w (i::l) = w i + deg w l := by
  simp [deg,multi,List.count_cons,mul_add,Finset.sum_add_distrib,mul_ite,add_comm]

omit [Fintype κ] in
theorem tsupport_jet (l : List κ) (f : (κ → ℝ) → ℝ) :
    tsupport (jet l f) ⊆ tsupport f := by
  induction l generalizing f with
  | nil => exact Subset.rfl
  | cons i l ih =>
    exact (ih (part i f)).trans ((closure_mono (support_part i)).trans (tsupport_fderiv_subset ℝ))

omit [DecidableEq κ] in
theorem test_zero : smoothTest (0 : (κ → ℝ) → ℝ) := by
  exact ⟨contDiff_const,HasCompactSupport.zero,by rw [tsupport_zero]; exact empty_subset _⟩

theorem jet_zero (l : List κ) : jet l (0 : (κ → ℝ) → ℝ) = 0 := by
  simpa using! jet_const_mul l 0 (test_zero (κ:=κ)).1

variable {ι J : Type*}

/-- The entry i differentiates the component row i along the word l i. -/
def array (l : ι → List κ) (row : ι → J) (u : J → (κ → ℝ) → ℝ) (x : κ → ℝ) (i : ι) :=
  jet (l i) (u (row i)) x

def family (l : ι → List κ) (row : ι → J) : Set ((κ → ℝ) → ι → ℝ) :=
  {v | ∃ u : J → (κ → ℝ) → ℝ, (∀ r, smoothTest (u r)) ∧ v = array l row u}

theorem array_cont (l : ι → List κ) (row : ι → J) {u : J → (κ → ℝ) → ℝ}
    (h : ∀ r, ContDiff ℝ ∞ (u r)) : Continuous (array l row u) :=
  continuous_pi fun i => (smooth_jet (l i) (h (row i))).continuous

end Reduction.Jets
