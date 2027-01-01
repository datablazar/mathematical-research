import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-! Real dilation weights can be replaced by positive integer weights while
preserving every equality of weighted multi-index degrees. The implication
is one-way. New equalities may occur after the replacement. -/
open Module
noncomputable section
namespace Reduction
variable {κ : Type*} [Fintype κ]

-- A fixed vector has finite support in a Hamel basis. Its image depends
-- continuously on the proposed basis images in the product topology.
private theorem positive_map (lam : κ → ℝ) (hlam : ∀ k, 0 < lam k) :
    ∃ F : ℝ →ₗ[ℚ] ℚ, ∀ k, 0 < F (lam k) := by
  let I := Free.ChooseBasisIndex ℚ ℝ
  let b : Basis I ℚ ℝ := Free.chooseBasis ℚ ℝ
  let U : Set (I → ℝ) := {v | ∀ k, 0 < b.constr ℚ v (lam k)}
  have opened : IsOpen U := by
    unfold U
    rw [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro k
    apply isOpen_lt continuous_const
    simp only [Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have member : (fun i => b i) ∈ U := by
    intro k
    rw [Basis.constr_apply,← Finsupp.linearCombination_apply,b.linearCombination_repr]
    exact hlam k
  have dense : DenseRange (fun v : I → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (f:=fun _ : I => fun r : ℚ => (r : ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨v,hv⟩ := dense.exists_mem_open opened ⟨_,member⟩
  refine ⟨b.constr ℚ v,?_⟩
  intro k
  apply (Rat.cast_pos (K:=ℝ)).mp
  simpa only [Basis.constr_apply,Finsupp.sum,Rat.smul_def,Rat.cast_id,
    Rat.cast_sum,Rat.cast_mul] using hv k

-- Use a common positive denominator for all the selected images.
private theorem clear_weights (q : κ → ℚ) (hq : ∀ k, 0 < q k) :
    ∃ (D : ℕ) (w : κ → ℕ), (∀ k, 0 < w k) ∧ ∀ k, (w k : ℚ) = D * q k := by
  let D := ∏ k, (q k).den
  have pos : 0 < D := Finset.prod_pos (fun k _ => (q k).den_pos)
  have rep (k : κ) : ∃ n : ℕ, (n : ℚ) = D * q k := by
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ k)
    refine ⟨c * (q k).num.toNat,?_⟩
    change D = (q k).den * c at hc
    rw [hc,Nat.cast_mul,Nat.cast_mul,mul_comm ((q k).den : ℚ),mul_assoc,
      Rat.den_mul_eq_num,← Int.cast_natCast (R:=ℚ) (q k).num.toNat,
      Int.toNat_of_nonneg (Rat.num_pos.mpr (hq k)).le]
  let w (k : κ) := Classical.choose (rep k)
  have eq (k : κ) : (w k : ℚ) = D * q k := Classical.choose_spec (rep k)
  refine ⟨D,w,?_,eq⟩
  intro k
  apply (Nat.cast_pos (α:=ℚ)).mp
  rw [eq]
  exact mul_pos (Nat.cast_pos.mpr pos) (hq k)

/-- One choice of positive integer weights preserves equal real weighted
degrees simultaneously for all natural multi-indices. -/
theorem integer_weights (lam : κ → ℝ) (hlam : ∀ k, 0 < lam k) :
    ∃ w : κ → ℕ, (∀ k, 0 < w k) ∧ ∀ a b : κ → ℕ,
      (∑ k, lam k * (a k : ℝ)) = (∑ k, lam k * (b k : ℝ)) →
      (∑ k, w k * a k) = (∑ k, w k * b k) := by
  obtain ⟨F,hF⟩ := positive_map lam hlam
  obtain ⟨D,w,pos,hw⟩ := clear_weights (fun k => F (lam k)) hF
  have image (a : κ → ℕ) :
      ((∑ k, w k * a k : ℕ) : ℚ) = D * F (∑ k, lam k * (a k : ℝ)) := by
    rw [Nat.cast_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul,hw,mul_comm (lam k),← nsmul_eq_mul (a k) (lam k),map_nsmul,nsmul_eq_mul]
    ring
  refine ⟨w,pos,?_⟩
  intro a b eq
  apply Nat.cast_injective (R:=ℚ)
  rw [image,image,eq]

end Reduction
#print axioms Reduction.integer_weights
