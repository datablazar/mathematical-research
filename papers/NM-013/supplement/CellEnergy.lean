import Gram
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The last counting step of the planar Fourier estimate, after the analytic recovery and colouring.
A frequency is indexed by its unit cell and its fractional position in that cell.
The cells can be padded to any finite box. There is no dependence on their number
in the conclusion. The number of fractional positions is 1/V in the paper. -/

namespace Planar
open Finset
open scoped InnerProductSpace

theorem cell_energy {I P K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (cells : Finset I) (pos : Finset P) (colours : Finset K)
    (inside outside : Finset (I × P))
    (hi : inside ⊆ cells ×ˢ pos) (ho : outside ⊆ cells ×ˢ pos)
    (colour : I × P → K) (hc : ∀ i ∈ inside, colour i ∈ colours)
    (x : I × P → H) (u : H) (m : ℝ) (hu : ‖u‖^2 = m)
    (diag : ∀ i ∈ inside, ‖x i‖^2 = m)
    (diff : ∀ i ∈ inside, ∀ j ∈ inside, colour i = colour j → i.1 ≠ j.1 →
      (cells.card : ℝ) * ‖⟪x i,x j⟫_ℂ‖ ≤ m)
    (small : ∀ i ∈ outside, (cells.card : ℝ) * ‖⟪x i,u⟫_ℂ‖ ≤ m) :
    (∑ i ∈ inside, ‖⟪x i,u⟫_ℂ‖^2) + (∑ i ∈ outside, ‖⟪x i,u⟫_ℂ‖^2) ≤
      (2*(colours.card : ℝ)+1) * pos.card * m^2 := by
  classical
  let tag : I × P → K × P := fun i => (colour i, i.2)
  have label : ∀ i ∈ inside, tag i ∈ colours ×ˢ pos := fun i h =>
    mem_product.mpr ⟨hc i h, (mem_product.mp (hi h)).2⟩
  have bound (t : K × P) :
      ∑ i ∈ inside.filter (fun i => tag i = t), ‖⟪x i,u⟫_ℂ‖^2 ≤ 2*m^2 := by
    let s := inside.filter (fun i => tag i = t)
    have project : ∀ i ∈ s, i.1 ∈ cells :=
      fun _ h => (mem_product.mp (hi (mem_filter.mp h).1)).1
    have same (i) (h : i ∈ s) (j) (k : j ∈ s) : tag i = tag j :=
      (mem_filter.mp h).2.trans (mem_filter.mp k).2.symm
    have inj : (s : Set (I × P)).InjOn Prod.fst := by
      intro i h j k e
      exact Prod.ext e (congrArg (fun p : K × P => p.2) (same i h j k))
    have size : (s.card : ℝ) ≤ cells.card := by
      exact_mod_cast card_le_card_of_injOn (s := s) (t := cells) Prod.fst (fun i h => project i h) inj
    apply Planar.characters s x u m hu (fun i h => diag i (mem_filter.mp h).1)
    intro i h j k ne
    exact (mul_le_mul_of_nonneg_right size (norm_nonneg _)).trans
      (diff i (mem_filter.mp h).1 j (mem_filter.mp k).1
        (congrArg (fun p : K × P => p.1) (same i h j k)) (fun e => ne (inj h k e)))
  have near : (∑ i ∈ inside, ‖⟪x i,u⟫_ℂ‖^2) ≤
      (colours.card : ℝ) * pos.card * (2*m^2) := by
    rw [← sum_fiberwise_of_maps_to label]
    apply (sum_le_sum fun t _ => bound t).trans
    rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
  have far : (∑ i ∈ outside, ‖⟪x i,u⟫_ℂ‖^2) ≤ (pos.card : ℝ) * m^2 := by
    rcases cells.eq_empty_or_nonempty with h | h
    · have e : outside = ∅ := by simpa [h] using ho
      rw [e, sum_empty]
      positivity
    have hn : 1 ≤ (cells.card : ℝ) := by exact_mod_cast card_pos.mpr h
    have count : (outside.card : ℝ) ≤ (cells.card : ℝ) * pos.card := by
      exact_mod_cast (card_le_card ho).trans_eq (card_product cells pos)
    apply le_of_mul_le_mul_left _ (by linarith : 0 < (cells.card : ℝ))
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _i ∈ outside, m^2 := by
        apply sum_le_sum
        intro i h'
        have sh := pow_le_pow_left₀ (by positivity) (small i h') 2
        rw [mul_pow] at sh
        exact (mul_le_mul_of_nonneg_right (by nlinarith : (cells.card : ℝ) ≤
          (cells.card : ℝ)^2) (sq_nonneg _)).trans sh
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right count (sq_nonneg _)
  exact (add_le_add near far).trans_eq (by ring)

end Planar
