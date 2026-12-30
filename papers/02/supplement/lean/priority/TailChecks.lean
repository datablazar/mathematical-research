import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Conditional checks for the paper's least-rank, settling and skipping arguments.
   The scheduler, convergence and computability hypotheses remain external. -/
namespace TailChecks

-- Times start at the chosen tail. The bit numbered b is known at time t
-- exactly when entered b t. A late bit requires a future coding action.
theorem leastRank (act : ℕ → ℕ) (code : ℕ → ℕ) (entered : ℕ → ℕ → Prop)
    (t n : ℕ) (least : ∀ i, act t ≤ act i)
    (repeatRule : ∀ i j, i < j → act i = act j → ∃ k, i < k ∧ k < j ∧ act k < act i)
    (order : ∀ b < n, code b ≤ act t)
    (selfBit : ∀ b < n, code b = act t → entered b t)
    (late : ∀ b < n, (∃ i, entered b i) → ¬entered b t → ∃ j, act j = code b) :
    (∀ i, act i = act t → i = t) ∧
    (∀ b < n, entered b t ↔ ∃ i, entered b i) := by
  constructor
  · intro i hi
    rcases lt_trichotomy i t with h | h | h
    · obtain ⟨k, _, _, hk⟩ := repeatRule i t h hi
      exact False.elim ((not_lt_of_ge (least k)) (hi ▸ hk))
    · exact h
    · obtain ⟨k, _, _, hk⟩ := repeatRule t i h hi.symm
      exact False.elim ((not_lt_of_ge (least k)) hk)
  · intro b hb
    refine ⟨fun h => ⟨t,h⟩, ?_⟩
    intro seen
    by_contra bad
    obtain ⟨j,hj⟩ := late b hb seen bad
    exact bad (selfBit b hb (le_antisymm (order b hb) (hj ▸ least j)))

-- One coordinate of the unshifted tail, in units of the least weight.
theorem ratio (x y z r ε : ℝ) (hy : 1 ≤ y) (hz : |z| ≤ r)
    (hx : |x-z| ≤ ε) (hδ : y-1 ≤ ε) :
    |x/y-z| ≤ (1+r)*ε := by
  have hpos : 0 < y := by linarith
  have he := (abs_nonneg _).trans hx
  have hr := (abs_nonneg _).trans hz
  have bound : |x-y*z| ≤ (1+r)*ε := by
    rw [show x-y*z = (x-z) + (-(y-1)*z) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hy)]
    have := mul_le_mul hδ hz (abs_nonneg _) he
    linarith
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).mpr
  exact bound.trans (le_mul_of_one_le_right (mul_nonneg (by linarith) he) hy)

-- At the proposed settling stage, smaller ranks are quiet. If a future
-- action occurs, choose its first time. Subsequent higher ranks can refund
-- at most one quarter of its loss, contradicting the strict lower estimate.
theorem settled (acts : ℕ → Prop) (s : ℕ) (p final lower loss : ℝ)
    (pos : 0 < loss) (estimate : p-loss/2 < lower) (valid : lower ≤ final)
    (budget : ∀ j ≥ s, acts j → (∀ i, s ≤ i → i < j → ¬ acts i) →
      final ≤ p-loss+loss/4) : ∀ j ≥ s, ¬acts j := by
  intro j hj hit
  classical
  have existsHit : ∃ i, s ≤ i ∧ acts i := ⟨j,hj,hit⟩
  obtain ⟨hk,ha⟩ := Nat.find_spec existsHit
  have h := budget _ hk ha (fun i hsi hi a => Nat.find_min existsHit hi ⟨hsi,a⟩)
  linarith

-- Monotonicity before and after a missing block plus one endpoint
-- comparison suffices, with no restrictions on intermediate readings.
theorem skipped (v : ℕ → ℝ) (u b : ℕ) (hu : u ≤ b)
    (left : ∀ i < u, v i ≤ v (i+1)) (right : ∀ i ≥ b, v i ≤ v (i+1))
    (bridge : v u ≤ v b) :
    Monotone (fun i => if i < u then v i else v (max i b)) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < u
  · rw [ite_eq_left h]
    split
    · exact left i h
    · have eq : i+1 = u := by omega
      rw [eq, max_eq_right hu]
      exact (show v i ≤ v u from eq ▸ left i h).trans bridge
  · rw [ite_eq_right h, ite_eq_right (show ¬i+1 < u by omega)]
    by_cases hb : b ≤ i
    · rw [max_eq_left hb, max_eq_left (by omega : b ≤ i+1)]
      exact right i hb
    · rw [max_eq_right (by omega : i ≤ b), max_eq_right (by omega : i+1 ≤ b)]
end TailChecks
