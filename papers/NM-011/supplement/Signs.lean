import Modulus
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Basic.Real.Sign

/-! Section 1. A finite polynomial sign description of the graph of a
modulus forces one fixed polynomial relation near zero. The sign description
is an input here. We construct the least uniform bound on an open cube
directly, without requiring a maximizing pair. Real quantifier elimination
and the closed-cube maximum in the manuscript are outside this module. -/

open Filter Topology
noncomputable section
namespace Division

/-- The false coordinate is the scale t and the true coordinate is the value w. -/
def atPair (t w : ℝ) : MvPolynomial Bool ℝ →+* ℝ :=
  MvPolynomial.eval fun b : Bool => if b then w else t

/-- One finite family of bivariate real polynomials and one predicate of
their signs define the graph of W for every sufficiently small positive t.
Zero polynomials and repetitions are allowed. -/
def SignGraph (W : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ P : Fin n → MvPolynomial Bool ℝ, ∃ rule : (Fin n → ℝ) → Prop,
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ w : ℝ, rule (fun i => (atPair t w (P i)).sign) ↔ w = W t

private theorem sign_stable {t y : ℝ} {P : MvPolynomial Bool ℝ}
    (h : P ≠ 0 → atPair t y P ≠ 0) :
    ∀ᶠ w : ℝ in 𝓝 y, (atPair t w P).sign = (atPair t y P).sign := by
  by_cases hp : P = 0
  · simp [hp]
  have hc : Continuous (fun w => atPair t w P) := by
    have hv : Continuous (fun w : ℝ => fun b : Bool => if b then w else t) := by
      apply continuous_pi
      intro i
      cases i
      · exact continuous_const
      · exact continuous_id
    exact P.continuous_eval.comp hv
  rcases lt_or_gt_of_ne (h hp) with hn | hp'
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hn)] with w hw
    exact (Real.sign_of_neg hw).trans (Real.sign_of_neg hn).symm
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp')] with w hw
    exact (Real.sign_of_pos hw).trans (Real.sign_of_pos hp').symm

/-- The signs cannot all remain locally constant along the vertical line
through a singleton fibre. A nonzero test polynomial must vanish. -/
theorem sign_fibre {n : ℕ} {P : Fin n → MvPolynomial Bool ℝ}
    {rule : (Fin n → ℝ) → Prop} {t y : ℝ}
    (graph : ∀ w : ℝ, rule (fun i => (atPair t w (P i)).sign) ↔ w = y) :
    ∃ i, P i ≠ 0 ∧ atPair t y (P i) = 0 := by
  by_contra! h
  have stable : ∀ᶠ w : ℝ in 𝓝 y, ∀ i, (atPair t w (P i)).sign = (atPair t y (P i)).sign :=
    eventually_all.mpr fun i => sign_stable (h i)
  have right : ∀ᶠ w : ℝ in 𝓝[>] y, y < w := eventually_mem_nhdsWithin
  obtain ⟨w,hw,he⟩ := (right.and (stable.filter_mono nhdsWithin_le_nhds)).exists
  apply hw.ne'
  apply (graph w).mp
  rw [funext he]
  exact (graph y).mpr rfl

private def pairExp : (Bool →₀ ℕ) ↪ ℕ × ℕ where
  toFun d := (d false, d true)
  inj' := by
    intro d e h
    ext b
    cases b
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- Transfer a nonzero bivariate relation to the distinct exponent pairs
used in the modulus estimate. -/
theorem polynomialGraph_of_mv {W : ℝ → ℝ} {P : MvPolynomial Bool ℝ}
    (hp : P ≠ 0) (vanish : ∀ᶠ t : ℝ in 𝓝[>] 0, atPair t (W t) P = 0) :
    PolynomialGraph W := by
  let c := fun p => P.coeff (Function.invFun pairExp p)
  have hc (d) : c (pairExp d) = P.coeff d := by
    unfold c
    rw [Function.leftInverse_invFun pairExp.injective d]
  refine ⟨P.support.map pairExp, (MvPolynomial.support_nonempty.mpr hp).map, c, ?_, ?_⟩
  · intro p h
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp h
    rw [hc]
    exact MvPolynomial.mem_support_iff.mp hd
  filter_upwards [vanish] with t ht
  rw [← ht, Finset.sum_map, atPair, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro d _
  rw [hc, Fintype.prod_bool]
  change P.coeff d * t ^ d false * W t ^ d true = P.coeff d * (W t ^ d true * t ^ d false)
  rw [mul_assoc, mul_comm (W t ^ d true)]

/-- The vanishing test may vary with t. Taking the product of all nonzero
tests gives a single nonzero polynomial valid for all small positive t. -/
theorem sign_polynomial {W : ℝ → ℝ} (graph : SignGraph W) : PolynomialGraph W := by
  classical
  obtain ⟨n,P,rule,h⟩ := graph
  let I := Finset.univ.filter fun i => P i ≠ 0
  apply polynomialGraph_of_mv (P := ∏ i ∈ I, P i)
  · exact Finset.prod_ne_zero_iff.mpr fun _ hi => (Finset.mem_filter.mp hi).2
  filter_upwards [h] with t ht
  obtain ⟨i,hi,hz⟩ := sign_fibre ht
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩) hz

/-- No common modulus specified by finitely many polynomial sign tests
can control a solution at the sharp irrational exponent. -/
theorem no_sign_modulus {A B C : ℝ → ℝ → ℝ → ℝ} {r K : ℝ} {W : ℝ → ℝ}
    (hr : 0 < r) (s : Solves A B C r)
    (graph : SignGraph W)
    (bound : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ W t ∧ W t ≤ K*t^(2-Real.sqrt 3))
    (controls : ∀ᶠ t : ℝ in 𝓝[>] 0, AtScale A r t (W t) ∧
        AtScale B r t (W t) ∧ AtScale C r t (W t)) : False :=
  no_polynomial_modulus hr s (sign_polynomial graph) bound controls

/-- Nonnegative bounds at scale t, common to all three coefficients on the
open cube. An infimum of these bounds need not be attained by any pair. -/
def modulusBounds (A B C : ℝ → ℝ → ℝ → ℝ) (r t : ℝ) : Set ℝ :=
  {b | 0 ≤ b ∧ AtScale A r t b ∧ AtScale B r t b ∧ AtScale C r t b}

def leastModulus (A B C : ℝ → ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  sInf (modulusBounds A B C r t)

/-- If even one common bound exists, the infimum is itself a common bound.
Thus graph membership can be expressed by the usual least-element formula. -/
theorem leastModulus_spec {A B C : ℝ → ℝ → ℝ → ℝ} {r t : ℝ}
    (h : (modulusBounds A B C r t).Nonempty) :
    IsLeast (modulusBounds A B C r t) (leastModulus A B C r t) := by
  have lower (f : ℝ → ℝ → ℝ → ℝ)
      (sel : ∀ b ∈ modulusBounds A B C r t, AtScale f r t b) :
      AtScale f r t (leastModulus A B C r t) := by
    intro x y z u v w hx hy hz hu hv hw dx dy dz
    exact le_csInf h fun b hb => sel b hb x y z u v w hx hy hz hu hv hw dx dy dz
  have hn : ∀ b ∈ modulusBounds A B C r t, 0 ≤ b := fun _ hb => hb.1
  exact ⟨⟨le_csInf h hn, lower A (fun _ hb => hb.2.1),
      lower B (fun _ hb => hb.2.2.1), lower C (fun _ hb => hb.2.2.2)⟩,
    fun _ hb => csInf_le ⟨0, hn⟩ hb⟩

/-- A formula for the graph using just comparisons and common bounds
whenever the set of bounds is nonempty. -/
theorem leastModulus_iff {A B C : ℝ → ℝ → ℝ → ℝ} {r t w : ℝ}
    (h : (modulusBounds A B C r t).Nonempty) :
    w = leastModulus A B C r t ↔
      w ∈ modulusBounds A B C r t ∧ ∀ b ∈ modulusBounds A B C r t, w ≤ b := by
  constructor
  · rintro rfl
    have hl := leastModulus_spec h
    exact ⟨hl.1, fun _ hb => hl.2 hb⟩
  · intro hw
    have hl : IsLeast (modulusBounds A B C r t) w := ⟨hw.1, fun _ hb => hw.2 _ hb⟩
    exact hl.csInf_eq.symm

/-- For any solution at the sharp exponent, the least uniform modulus on
the open cube has no finite polynomial sign description near scale zero. -/
theorem no_sign_least_modulus {A B C : ℝ → ℝ → ℝ → ℝ} {r K : ℝ}
    (hr : 0 < r) (hk : 0 ≤ K) (s : Solves A B C r)
    (ha : OnCube A r K (2-Real.sqrt 3))
    (hb : OnCube B r K (2-Real.sqrt 3))
    (hc : OnCube C r K (2-Real.sqrt 3)) :
    ¬ SignGraph (leastModulus A B C r) := by
  intro graph
  have admissible (t : ℝ) (ht : 0 < t) :
      K*t^(2-Real.sqrt 3) ∈ modulusBounds A B C r t :=
    ⟨mul_nonneg hk (Real.rpow_nonneg ht.le _),
      fun x y z u v w => ha x y z u v w t, fun x y z u v w => hb x y z u v w t,
      fun x y z u v w => hc x y z u v w t⟩
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  apply no_sign_modulus (K := K) hr s graph
  · filter_upwards [pos] with t ht
    have spec := leastModulus_spec ⟨_, admissible t ht⟩
    exact ⟨spec.1.1, spec.2 (admissible t ht)⟩
  filter_upwards [pos] with t ht
  exact (leastModulus_spec ⟨_, admissible t ht⟩).1.2

end Division
