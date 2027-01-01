import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
The dates are the only calendar inputs. We count all oriented differences,
including zero, and derive the identity for the complex spectral window.
-/

noncomputable section
namespace NineVisits

abbrev Dates := Fin 9 → ℕ

def C : Dates := ![0, 1, 3, 4, 5, 7, 9, 10, 12]
def D : Dates := ![0, 1, 3, 5, 6, 8, 9, 10, 12]

def adjacent (t : Dates) : List ℕ :=
  List.ofFn fun i : Fin 8 => t i.succ - t i.castSucc

def signed (t : Dates) : List ℤ :=
  (List.ofFn fun i => List.ofFn fun j => (t i : ℤ) - t j).flatten

def distances (t : Dates) : List ℤ :=
  (signed t).filter fun d => 0 < d

theorem increasing : StrictMono C ∧ StrictMono D := by
  rw [Fin.strictMono_iff_lt_succ, Fin.strictMono_iff_lt_succ]
  decide

theorem gap_counts :
    (adjacent C).Perm [1, 1, 1, 1, 2, 2, 2, 2] ∧
    (adjacent D).Perm [1, 1, 1, 1, 2, 2, 2, 2] ∧
    adjacent C ≠ adjacent D ∧ adjacent C ≠ (adjacent D).reverse := by
  refine ⟨(List.perm_insertionSort (· ≤ ·) (adjacent C)).symm,
    (List.perm_insertionSort (· ≤ ·) (adjacent D)).symm, ?_, ?_⟩ <;> decide

theorem same_adjacent : (adjacent C).Perm (adjacent D) :=
  gap_counts.1.trans gap_counts.2.1.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem same_signed : (signed C).Perm (signed D) := by
  have h : List.insertionSort (· ≤ ·) (signed C) = List.insertionSort (· ≤ ·) (signed D) := by decide
  refine (List.perm_insertionSort (· ≤ ·) (signed C)).symm.trans ?_
  rw [h]
  exact List.perm_insertionSort (· ≤ ·) (signed D)

theorem same_distances : (distances C).Perm (distances D) ∧ (distances C).length = 36 :=
  ⟨same_signed.filter _, by decide⟩

/-- Control moving D's second visit from time 1 to 2. -/
def shifted : Dates := ![0, 2, 3, 5, 6, 8, 9, 10, 12]

theorem shift_control :
    (adjacent C).Perm (adjacent shifted) ∧ ¬ (distances C).Perm (distances shifted) := by
  refine ⟨gap_counts.1.trans (List.perm_insertionSort (· ≤ ·) (adjacent shifted)), ?_⟩
  intro h
  exact (by decide : (distances C).count 3 ≠ (distances shifted).count 3)
    (List.perm_iff_count.mp h 3)

def phase (ω : ℝ) (k : ℤ) : ℂ := Complex.exp (ω * (k : ℂ) * Complex.I)

/-- Squared modulus of the mean complex exponential at frequency f. -/
def window (t : Dates) (f : ℝ) : ℝ :=
  ‖(∑ i, phase (2 * Real.pi * f) (t i)) / 9‖ ^ 2

private theorem phase_sub (ω : ℝ) (k l : ℤ) :
    phase ω k * starRingEnd ℂ (phase ω l) = phase ω (k - l) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_intCast,
    Complex.conj_I, ← Complex.exp_add, Int.cast_sub]
  congr 1
  ring

theorem fourier_identity (t : Dates) (ω : ℝ) :
    (Complex.normSq (∑ i, phase ω (t i)) : ℂ) = ((signed t).map (phase ω)).sum := by
  rw [← Complex.mul_conj, map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, phase_sub, signed, List.map_flatten, List.map_ofFn,
    List.sum_flatten, List.sum_ofFn, Function.comp_apply]

theorem same_window (f : ℝ) : window C f = window D f := by
  simp only [window, norm_div, div_pow, Complex.sq_norm]
  apply congrArg (fun n : ℝ => n / Complex.normSq (9 : ℂ))
  apply Complex.ofReal_injective
  rw [fourier_identity, fourier_identity]
  exact (same_signed.map _).sum_eq

end NineVisits
