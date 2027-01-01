import Parameter

/-! Section 5. Positive integral dilation of every exponent leaves each
admissibility test unchanged and multiplies the infimum by the same
factor. This applies without a minimiser, including at nonpositive
thresholds. For the monomial application the no-divisor condition is
preserved separately. -/

open Finset
noncomputable section
namespace Division.Parameter

variable {κ : Type*} {d : ℕ}

theorem admissible_scale (a : Fin d → ℤ) {m : ℕ} (hm : 0 < m) (i : Fin d) :
    First.Admissible (fun j => (m : ℤ) * a j) i ↔ First.Admissible a i := by
  have h : 0 < (m : ℤ) := by exact_mod_cast hm
  simp only [First.Admissible,mul_nonneg_iff_of_pos_left h]

theorem Q_scale (a : Fin d → ℤ) (m : ℕ) (w : Fin d → ℝ) (i : Fin d) :
    First.Q (fun j => (m : ℤ) * a j) w i = (m : ℝ) * First.Q a w i := by
  simp only [First.Q,First.Delta,Int.cast_mul,Int.cast_natCast,mul_add,mul_sum,mul_assoc]

/-- The same order and the same weights witness feasibility on both sides. -/
theorem feasible_scale {n : ℕ} (a : κ → Fin (n+1) → ℤ) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    (m : ℝ) * t ∈ feasible (fun k j => (m : ℤ) * a k j) ↔ t ∈ feasible a := by
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  have e (σ : Equiv.Perm (Fin (n+1))) (k : κ) :
      reorder (fun k j => (m : ℤ) * a k j) σ k = fun j => (m : ℤ) * reorder a σ k j := rfl
  simp only [feasible,ordered,Set.mem_ofPred_eq,e,admissible_scale _ hm,
    Q_scale,mul_le_mul_iff_of_pos_left h]

theorem no_divisor_scale (r : Fin d → ℕ) (s : κ → Fin d → ℕ) {m : ℕ} (hm : 0 < m) :
    (∀ k, ¬ ∀ j, m * s k j ≤ m * r j) ↔ ∀ k, ¬ ∀ j, s k j ≤ r j := by
  simp only [Nat.mul_le_mul_left_iff hm]

variable [Fintype κ] [Nonempty κ] {n : ℕ}

private theorem feasible_nonempty (a : κ → Fin (n+1) → ℤ) : (feasible a).Nonempty := by
  obtain ⟨z,hz⟩ := nonempty a
  exact ⟨z,feasible_iff.mpr ⟨z,hz,le_rfl⟩⟩

theorem tau_scale (a : κ → Fin (n+1) → ℤ) {m : ℕ} (hm : 0 < m) :
    tau (fun k j => (m : ℤ) * a k j) = (m : ℝ) * tau a := by
  have h : 0 < (m : ℝ) := by exact_mod_cast hm
  rw [threshold_inf,threshold_inf]
  apply le_antisymm
  · apply (div_le_iff₀' h).mp
    apply le_csInf (feasible_nonempty a)
    intro t ht
    exact (div_le_iff₀' h).mpr (csInf_le (bounded _) ((feasible_scale a hm t).mpr ht))
  apply le_csInf (feasible_nonempty _)
  intro t ht
  apply (le_div_iff₀' h).mp
  apply csInf_le (bounded a)
  apply (feasible_scale a hm _).mp
  rwa [mul_div_cancel₀ _ h.ne']

/-- Scaling the natural exponents of both target and generators, with
subtraction in ℤ so that negative differences are retained. -/
theorem tau_scale_exponents (r : Fin (n+1) → ℕ) (s : κ → Fin (n+1) → ℕ)
    {m : ℕ} (hm : 0 < m) :
    tau (fun k j => ((m * r j : ℕ) : ℤ) - ((m * s k j : ℕ) : ℤ)) =
      (m : ℝ) * tau (fun k j => (r j : ℤ) - (s k j : ℤ)) := by
  simpa only [Nat.cast_mul,mul_sub] using tau_scale (fun k j => (r j : ℤ) - (s k j : ℤ)) hm

end Division.Parameter
#print axioms Division.Parameter.tau_scale
#print axioms Division.Parameter.tau_scale_exponents
