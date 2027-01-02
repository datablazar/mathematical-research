import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Basic.ENNReal.Operations
set_option autoImplicit false
open scoped ENNReal
open Set

/-- Countably many tests may be forced to diverge on a common dense G-delta.
No triangle inequality on the functionals is assumed. -/
theorem Individual.simultaneous {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [Countable ι] (D : Set X) (dens : Dense D)
    (F : ι → X → ℝ≥0∞)
    (op : ∀ i (n : ℕ), IsOpen {x | (n : ℝ≥0∞) < F i x})
    (high : ∀ i (n : ℕ), ∃ x, ‖x‖ ≤ 1 ∧ (n : ℝ≥0∞) < F i x)
    (grow : ∀ i (k : ℕ), 0 < k → ∀ v, F i ((k : ℝ) • v) ≤ k * F i v)
    (shift : ∀ i p, p ∈ D → ∃ C : ℕ, ∀ v, F i v ≤ F i (p + v) + C) :
    IsGδ {x | ∀ i, F i x = ∞} ∧ Dense {x | ∀ i, F i x = ∞} := by
  let S : ι × ℕ → Set X := fun a => {x | (a.2 : ℝ≥0∞) < F a.1 x}
  have So : ∀ a, IsOpen (S a) := fun a => op a.1 a.2
  have Sd : ∀ a, Dense (S a) := by
    rintro ⟨i,n⟩
    apply dense_iff_inter_open.mpr
    intro U ho ne
    obtain ⟨p, hp, pu⟩ := dens.exists_mem_open ho ne
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho p pu
    obtain ⟨C, hc⟩ := shift i p hp
    obtain ⟨k, hk⟩ := exists_nat_gt r⁻¹
    have kp : 0 < (k : ℝ) := (inv_pos.mpr hr).trans hk
    obtain ⟨x, hx, big⟩ := high i (k * (n + C))
    let v := (k : ℝ)⁻¹ • x
    refine ⟨p + v, sub ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have h := (inv_lt_comm₀ kp hr).mpr hk
      rw [show v = (k : ℝ)⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr kp)]
      exact (mul_le_of_le_one_right (inv_pos.mpr kp).le hx).trans_lt h
    · change (n : ℝ≥0∞) < F i (p + v)
      by_contra! h
      have vk : (k : ℝ) • v = x := smul_inv_smul₀ kp.ne' x
      have kpos : 0 < k := by exact_mod_cast kp
      have hi := grow i k kpos v
      rw [vk] at hi
      rw [Nat.cast_mul, Nat.cast_add] at big
      exact big.not_ge (hi.trans
        (mul_le_mul_right (hc v |>.trans (add_le_add_left h _)) _))
  have eq : {x | ∀ i, F i x = ∞} = ⋂ a, S a := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx a
      change (a.2 : ℝ≥0∞) < F a.1 x
      rw [show F a.1 x = ∞ from hx a.1]
      exact ENNReal.natCast_lt_top _
    · intro hx i
      by_contra h
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h
      exact hn.not_ge (le_of_lt (hx (i,n)))
  rw [eq]
  exact ⟨IsGδ.iInter_of_isOpen So, dense_iInter_of_isOpen So Sd⟩
