import VectorLine

/-! An explicit finite expansion of the example into admissible modes.
For a cosine both signed frequencies must satisfy the constraint.
The zero mode is unrestricted. The target of A may, in particular, be
a complex vector space viewed over the reals. -/
open MeasureTheory Finset Real
noncomputable section
namespace Concentration
variable {ι : Type*} [Fintype ι] {k : ι → ℤ} {M N K : ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : H}
  {G : Type*} [AddCommGroup G] [Module ℝ G] {A : (ι → ℤ) → H →ₗ[ℝ] G}

def cosines (A : (ι → ℤ) → H →ₗ[ℝ] G) (N : ℕ) : Submodule ℝ ((ι → ℝ) → H) :=
  Submodule.span ℝ {F | ∃ (r : ι → ℤ) (u : H), (∀ i, (r i).natAbs ≤ N) ∧
    (r ≠ 0 → A r u = 0 ∧ A (-r) u = 0) ∧ F = (fun x => cos (phase r x) • u)}

theorem phase_smul (m : ℤ) (k : ι → ℤ) (x : ι → ℝ) :
    phase (m • k) x = (m:ℝ) * phase k x := by
  simp only [phase,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.cast_mul,mul_sum,mul_assoc]

theorem expansion (M : ℕ) (k : ι → ℤ) (v : H) :
    lineField M k v = (M:ℝ)⁻¹ • ∑ a ∈ range M, ∑ b ∈ range M,
      (fun x => cos (phase (((a:ℤ)-b) • k) x) • v) := by
  funext x
  have apply_sum (s : Finset ℕ) (g : ℕ → (ι → ℝ) → H) :
      (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := Finset.sum_apply x s g
  simp only [lineField,fejer,div_eq_inv_mul,mul_smul,Pi.smul_apply,apply_sum,sum_smul,
    phase_smul,Int.cast_sub,Int.cast_natCast]

theorem line_in_cosines (along : ∀ m : ℤ, m ≠ 0 → A (m • k) v = 0)
    (hk : ∀ i, (k i).natAbs ≤ K) (size : M * K ≤ N) :
    lineField M k v ∈ cosines A N := by
  rw [expansion]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.sum_mem
  intro b hb
  apply Submodule.subset_span
  let m := (a:ℤ) - b
  refine ⟨m • k, v, ?_, ?_, rfl⟩
  · intro i
    have a' := mem_range.mp ha
    have b' := mem_range.mp hb
    have bound : m.natAbs ≤ M := by unfold m; omega
    rw [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Int.natAbs_mul]
    exact (Nat.mul_le_mul bound (hk i)).trans size
  · intro h
    have nonzero : m ≠ 0 := by intro e; rw [e, zero_smul] at h; contradiction
    rw [← neg_smul]
    exact ⟨along m nonzero, along (-m) (neg_ne_zero.mpr nonzero)⟩

theorem degree_log (hk : 0 < K) (hn : (8*K)^2 ≤ N) :
    4 ≤ N / K ∧ log (N:ℝ) ≤ 2 * log (((N / K : ℕ) : ℝ) / 4) := by
  have lower : 4 ≤ N / K := by
    rw [Nat.le_div_iff_mul_le hk]
    nlinarith
  refine ⟨lower, ?_⟩
  let t := ((N / K : ℕ) : ℝ) / 4
  have kp : (0:ℝ) < K := by exact_mod_cast hk
  have np : ((8:ℝ)*K)^2 ≤ N := by exact_mod_cast hn
  have pos : 0 < (N:ℝ) := (by positivity : 0 < ((8:ℝ)*K)^2).trans_le np
  have le : (N:ℝ) ≤ (8*K)*t := by
    have m : 4 ≤ ((N / K : ℕ) : ℝ) := by exact_mod_cast lower
    have next : (N:ℝ) < ((N / K : ℕ) : ℝ) * K + K := by
      exact_mod_cast Nat.lt_div_mul_add (a := N) hk
    unfold t
    nlinarith
  have a : (8:ℝ)*K ≤ t := le_of_mul_le_mul_left (by rw [← sq]; exact np.trans le)
    (by positivity : (0:ℝ) < 8*K)
  have z := Real.log_le_log pos (le.trans (show (8:ℝ)*K*t ≤ t^2 by nlinarith))
  simpa only [Real.log_pow,Nat.cast_ofNat] using z

end Concentration
#print axioms Concentration.line_in_cosines
#print axioms Concentration.degree_log
