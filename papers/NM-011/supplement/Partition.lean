import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 4. Finite allocation at a point of the dense coordinate set.
A choice b determines a generator tag b, a quotient q b and a scale h b.
The algebra allows repeated generators and ties between any of the scales.
The derivative bounds for individual factors are inputs to the cost estimate. -/

open Finset
noncomputable section
namespace Division

structure Cutoff (ψ : ℝ → ℝ) : Prop where
  bounds : ∀ t, 0 ≤ t → 0 ≤ ψ t ∧ ψ t ≤ 1
  plateau : ∀ t, 0 ≤ t → t ≤ 1 → ψ t = 1
  stop : ∀ t, 2 ≤ t → ψ t = 0

variable {ι : Type*} {ψ : ℝ → ℝ} {h : ι → ℝ} {E : Finset ι}

def eta (ψ : ℝ → ℝ) (h : ι → ℝ) (E : Finset ι) (b : ι) : ℝ :=
  ∏ c ∈ E, ψ (h b / h c)

def denominator (ψ : ℝ → ℝ) (h : ι → ℝ) (E : Finset ι) : ℝ :=
  ∑ b ∈ E, eta ψ h E b

def theta (ψ : ℝ → ℝ) (h : ι → ℝ) (E : Finset ι) (b : ι) : ℝ :=
  eta ψ h E b / denominator ψ h E

theorem eta_bounds (hp : Cutoff ψ) (hh : ∀ c ∈ E, 0 < h c) {b : ι} (hb : b ∈ E) :
    0 ≤ eta ψ h E b ∧ eta ψ h E b ≤ 1 := by
  have a (c : ι) (hc : c ∈ E) := hp.bounds _ (div_nonneg (hh b hb).le (hh c hc).le)
  exact ⟨prod_nonneg fun c hc => (a c hc).1,
    prod_le_one₀ (fun c hc => (a c hc).1) (fun c hc => (a c hc).2)⟩

theorem one_le_denominator (hp : Cutoff ψ) (hh : ∀ c ∈ E, 0 < h c) (hne : E.Nonempty) :
    1 ≤ denominator ψ h E := by
  obtain ⟨b,hb,hmin⟩ := E.exists_min_image h hne
  have unit : eta ψ h E b = 1 := prod_eq_one fun c hc =>
    hp.plateau _ (div_nonneg (hh b hb).le (hh c hc).le) ((div_le_one (hh c hc)).mpr (hmin c hc))
  exact unit.ge.trans (single_le_sum (fun _ hi => (eta_bounds hp hh hi).1) hb)

theorem theta_bounds (hp : Cutoff ψ) (hh : ∀ c ∈ E, 0 < h c) {b : ι} (hb : b ∈ E) :
    0 ≤ theta ψ h E b ∧ theta ψ h E b ≤ 1 := by
  have hd := one_le_denominator hp hh ⟨b,hb⟩
  have he := eta_bounds hp hh hb
  exact ⟨div_nonneg he.1 (zero_le_one.trans hd),
    (div_le_one (zero_lt_one.trans_le hd)).mpr (he.2.trans hd)⟩

theorem sum_theta (hp : Cutoff ψ) (hh : ∀ c ∈ E, 0 < h c) (hne : E.Nonempty) :
    ∑ b ∈ E, theta ψ h E b = 1 := by
  have hd := one_le_denominator hp hh hne
  simp only [theta,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ (zero_lt_one.trans_le hd).ne'

theorem theta_active (hp : Cutoff ψ) (hh : ∀ c ∈ E, 0 < h c)
    {b : ι} (active : theta ψ h E b ≠ 0) (c : ι) (hc : c ∈ E) : h b < 2 * h c := by
  by_contra! bad
  have z : eta ψ h E b = 0 :=
    prod_eq_zero hc (hp.stop _ ((le_div_iff₀ (hh c hc)).mpr bad))
  exact active (by rw [theta,z,zero_div])

-- The weak inequality persists even at ties and limiting coordinate faces.
theorem theta_support {X : Type*} [TopologicalSpace X] {H : X → ι → ℝ}
    (hp : Cutoff ψ) (cont : ∀ i, Continuous (fun x => H x i)) {b : ι} {x : X}
    (hx : x ∈ closure {y | (∀ c ∈ E, 0 < H y c) ∧ theta ψ (H y) E b ≠ 0})
    (c : ι) (hc : c ∈ E) : H x b ≤ 2 * H x c := by
  have closed : IsClosed {y | H y b ≤ 2 * H y c} :=
    isClosed_le (cont b) (continuous_const.mul (cont c))
  refine closure_minimal ?_ closed hx
  intro y hy
  exact (theta_active hp hy.1 hy.2 c hc).le

-- For a product-rule term of total order ∑ ν, charge every reciprocal scale to h b.
theorem product_cost {b : ι} (hb : 0 < h b) (support : ∀ c ∈ E, h b ≤ 2 * h c)
    (ν : ι → ℕ) (K u : ι → ℝ) (hk : ∀ c ∈ E, 0 ≤ K c)
    (localBound : ∀ c ∈ E, |u c| ≤ K c * (1 / h c) ^ ν c) :
    |∏ c ∈ E, u c| ≤ (∏ c ∈ E, K c) * (2 / h b) ^ (∑ c ∈ E, ν c) := by
  rw [abs_prod,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
  intro c hc
  have a := support c hc
  have pos : 0 < h c := by linarith
  have le : (1:ℝ) / h c ≤ 2 / h b := (div_le_div_iff₀ pos hb).mpr (by rwa [one_mul])
  exact (localBound c hc).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg zero_le_one pos.le) le _) (hk c hc))

def signedCutoff (χ : ι → ℝ) (E : Finset ι) : ℝ :=
  (-1:ℝ)^(E.card+1) * ∏ c ∈ E, χ c

def piece (ψ : ℝ → ℝ) (h χ q : ι → ℝ) (E : Finset ι) (b : ι) : ℝ :=
  signedCutoff χ E * theta ψ h E b * q b

theorem piece_bound (hp : Cutoff ψ) (hh : ∀ c ∈ E, 0 < h c) {b : ι} (hb : b ∈ E)
    {χ : ι → ℝ} (hχ : ∀ c ∈ E, |χ c| ≤ 1) (q : ι → ℝ) :
    |piece ψ h χ q E b| ≤ |q b| := by
  have bound := prod_le_one₀ (fun c _ => abs_nonneg (χ c)) hχ
  have ht := theta_bounds hp hh hb
  unfold piece signedCutoff
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_prod,
    abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left ht.1 bound).trans ht.2)

variable [DecidableEq ι] {U : Finset ι} {χ : ι → ℝ}

theorem inclusion_exclusion (cover : ∃ b ∈ U, χ b = 1) :
    ∑ E ∈ U.powerset.erase ∅, signedCutoff χ E = 1 := by
  obtain ⟨b,hb,one⟩ := cover
  have z : ∏ c ∈ U, (1 + -χ c) = 0 := prod_eq_zero hb (by simp [one])
  rw [prod_one_add] at z
  have split := sum_erase_add U.powerset (fun E => ∏ c ∈ E, -χ c)
    (show (∅ : Finset ι) ∈ U.powerset by simp)
  rw [z,prod_empty] at split
  have sign (E : Finset ι) : signedCutoff χ E = -(∏ c ∈ E, -χ c) := by
    rw [signedCutoff,prod_neg,pow_succ]
    ring
  simp only [sign,sum_neg_distrib]
  linarith only [split]

variable {γ : Type*} [DecidableEq γ]

-- Sum the assigned pieces over all choices with the same generator.
def allocated (ψ : ℝ → ℝ) (h χ q : ι → ℝ) (U : Finset ι) (tag : ι → γ) (s : γ) : ℝ :=
  ∑ E ∈ U.powerset.erase ∅, ∑ b ∈ E with tag b = s, piece ψ h χ q E b

theorem partition_identity (hp : Cutoff ψ) (hh : ∀ c ∈ U, 0 < h c)
    (cover : ∃ b ∈ U, χ b = 1) (S : Finset γ) (tag : ι → γ) (gen : γ → ℝ)
    (q : ι → ℝ) (target : ℝ) (labels : ∀ b ∈ U, tag b ∈ S)
    (identity : ∀ b ∈ U, gen (tag b) * q b = target) :
    ∑ s ∈ S, gen s * allocated ψ h χ q U tag s = target := by
  unfold allocated
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ E ∈ U.powerset.erase ∅, signedCutoff χ E * target := by
      apply sum_congr rfl
      intro E he
      have sub := mem_powerset.mp (mem_erase.mp he).2
      have ne := ne_empty_iff_nonempty.mp (mem_erase.mp he).1
      have denom := sum_theta hp (fun c hc => hh c (sub hc)) ne
      calc
        _ = ∑ b ∈ E, gen (tag b) * piece ψ h χ q E b := by
          rw [← sum_fiberwise_of_maps_to (fun b hb => labels b (sub hb))
            (fun b => gen (tag b) * piece ψ h χ q E b)]
          apply sum_congr rfl
          intro s _
          apply sum_congr rfl
          intro b hb
          rw [(mem_filter.mp hb).2]
        _ = ∑ b ∈ E, theta ψ h E b * (signedCutoff χ E * target) := by
          apply sum_congr rfl
          intro b hb
          rw [piece,← identity b (sub hb)]
          ring
        _ = _ := by rw [← sum_mul,denom,one_mul]
    _ = _ := by rw [← sum_mul,inclusion_exclusion cover,one_mul]

end Division
