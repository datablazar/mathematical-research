import SharpDegree
import Scaling

/-! Corollary to the sharp degree theorem. For any interval with
nonnegative left endpoint construct actual nonnegative exponents
with no dividing generator. Irrationality is over the rationals. -/

noncomputable section
namespace Division.Parameter
open Degree

private theorem multiple {u v x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hs : x < v-u) :
    ∃ m : ℕ, 0 < m ∧ u < m*x ∧ m*x < v := by
  let k := ⌊u/x⌋₊
  refine ⟨k+1,Nat.succ_pos k,?_,?_⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  have small : (k : ℝ)*x ≤ u := (le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg hu hx.le))
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith

/-- Every nonempty positive interval, even one adjacent to zero,
contains an irrational value of the finite threshold formula. The
target is m in every coordinate. The generators have entries
m times those of the sharp family. -/
theorem dense {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ n m : ℕ, 0 < m ∧
      (∀ k, ¬ ∀ j, m * generator n k j ≤ m) ∧
      let a := fun k j => (m : ℤ) - ((m * generator n k j : ℕ) : ℤ)
      u < tau a ∧ tau a < v ∧ Irrational (tau a) := by
  obtain ⟨n,hpos,hsmall⟩ := small_step (sub_pos.mpr huv)
  obtain ⟨m,hm,low,high⟩ := multiple hu hpos hsmall
  refine ⟨n,m,hm,?_,?_⟩
  · simpa only [mul_one] using
      (no_divisor_scale (fun _ => 1) (generator n) hm).mpr (no_divisor n)
  have mul : tau (fun k j => (m : ℤ) - ((m * generator n k j : ℕ) : ℤ)) =
      (m : ℝ) * tau (family n) := by
    simpa only [mul_one,Nat.cast_one,generator_difference] using
      tau_scale_exponents (fun _ => 1) (generator n) hm
  dsimp only
  rw [mul]
  exact ⟨low,high,(irrational_step n).natCast_mul hm.ne'⟩

end Division.Parameter
#print axioms Division.Parameter.dense
