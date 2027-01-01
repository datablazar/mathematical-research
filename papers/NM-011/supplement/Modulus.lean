import Sharp
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Monoid

/-! The irrational endpoint and algebraic moduli in Section 1. A polynomial
relation is supplied as its finite, nonempty support and nonzero coefficients.
No quantifier elimination or construction of a semialgebraic modulus is assumed
as a formal theorem. -/
open Filter Topology
noncomputable section
namespace Division

/-- For all sufficiently small positive t, (t,W(t)) lies on one fixed
nonzero real bivariate polynomial. Exponent pairs are distinct by construction. -/
def PolynomialGraph (W : ℝ → ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ), S.Nonempty ∧ ∃ c : ℕ × ℕ → ℝ,
    (∀ p ∈ S, c p ≠ 0) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, (∑ p ∈ S, c p * t^p.1 * W t ^ p.2) = 0

private def weight (α : ℝ) (p : ℕ × ℕ) : ℝ := (p.1:ℝ) + α*p.2

private theorem weights_injective {α : ℝ} (hα : Irrational α) :
    Function.Injective (weight α) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ e
  change (i:ℝ) + α*j = u + α*v at e
  by_cases h : j = v
  · subst v
    have a : (i:ℝ) = u := add_right_cancel e
    exact Prod.ext (Nat.cast_injective (R:=ℝ) a) rfl
  exfalso
  apply hα.ne_rational ((u:ℤ)-i) ((j:ℤ)-v)
  push_cast
  apply (eq_div_iff (sub_ne_zero.mpr (show (j:ℝ) ≠ v by exact_mod_cast h))).mpr
  linarith only [e]

-- Increase the exponent in the minimal term while keeping its weight
-- below the original weights of all the other terms.
private theorem separated {α : ℝ} (hα : Irrational α) (ha : α < 1)
    {S : Finset (ℕ × ℕ)} (hs : S.Nonempty) :
    ∃ p ∈ S, ∃ β : ℝ, α < β ∧ β < 1 ∧
      ∀ q ∈ S.erase p, weight β p < weight α q := by
  obtain ⟨p,hp,m⟩ := S.exists_min_image (weight α) hs
  have ev : ∀ᶠ β in 𝓝[>] α, ∀ q ∈ S.erase p, weight β p < weight α q := by
    apply (eventually_all_finset _).mpr
    intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have l := lt_of_le_of_ne (m q mem) (fun e => ne (weights_injective hα e.symm))
    have u : Continuous (fun b => weight b p) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact (u.continuousWithinAt (x:=α) (s := Set.Ioi α)).tendsto.eventually (gt_mem_nhds l)
  exact ⟨p,hp,((eventually_mem_nhdsWithin (a:=α) (s:=Set.Ioi α)).and
    ((show ∀ᶠ b in 𝓝[>] α, b < 1 from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)).and ev)).exists⟩

private theorem monomial {t : ℝ} (ht : 0 < t) (a : ℝ) (p : ℕ × ℕ) :
    t^(weight a p) = t^p.1*(t^a)^p.2 := by
  rw [weight,Real.rpow_add ht,Real.rpow_natCast,Real.rpow_mul_natCast ht.le]

private theorem remainder {S : Finset (ℕ × ℕ)} {α w : ℝ}
    (sep : ∀ q ∈ S, w < weight α q) (c : ℕ × ℕ → ℝ) (K : ℝ) :
    Tendsto (fun t : ℝ => ∑ q ∈ S, |c q| * K^q.2 * t^(weight α q - w))
      (𝓝[>] 0) (𝓝 0) := by
  have h (q) (hq : q ∈ S) :
      Tendsto (fun t : ℝ => |c q| * K^q.2 * t^(weight α q - w)) (𝓝[>] 0) (𝓝 0) := by
    have d := sub_pos.mpr (sep q hq)
    have z := (Real.continuous_rpow_const d.le).continuousAt (x:=0)
    have a := (z.continuousWithinAt (s:=Set.Ioi 0)).tendsto.const_mul (|c q| * K^q.2)
    simpa only [Real.zero_rpow d.ne',mul_zero] using a
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum S h

/-- An upper bound of irrational order below one for a nonnegative algebraic
modulus improves strictly near zero, even without continuity or monotonicity. -/
theorem improve_modulus {α K : ℝ} {W : ℝ → ℝ} (hα : Irrational α) (ha : α < 1)
    (graph : PolynomialGraph W)
    (bound : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ W t ∧ W t ≤ K*t^α) :
    ∃ β : ℝ, α < β ∧ β < 1 ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, W t < t^β := by
  obtain ⟨S,hs,c,hc,hrel⟩ := graph
  obtain ⟨p,hp,β,hb,hl,sep⟩ := separated hα ha hs
  refine ⟨β,hb,hl,?_⟩
  have small := (remainder sep c K).eventually (gt_mem_nhds (abs_pos.mpr (hc p hp)))
  filter_upwards [eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0),
    hrel,bound,small] with t ht rel hw lt
  change 0 < t at ht
  by_contra! large
  let f := fun q : ℕ × ℕ => c q * t^q.1 * W t ^ q.2
  have eq : (∑ q ∈ S.erase p, f q) = -f p :=
    by linarith only [(S.sum_erase_add f hp).trans rel]
  have ab (q : ℕ × ℕ) : |f q| = |c q| * t^q.1 * W t ^ q.2 := by
    simp only [f,abs_mul,abs_pow,abs_of_pos ht,abs_of_nonneg hw.1]
  have lead : |c p| *t^(weight β p) ≤ |f p| := by
    rw [ab,monomial ht,mul_assoc (|c p|) _ (W t ^ p.2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.rpow_pos_of_pos ht β).le large _) (by positivity)) (abs_nonneg _)
  have rest (q : ℕ × ℕ) :
      |f q| ≤ |c q| * K^q.2 * t^(weight α q-weight β p)*t^(weight β p) := by
    rw [ab,mul_assoc (|c q| * K^q.2),← Real.rpow_add ht,sub_add_cancel,monomial ht]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 q.2)
      (show 0 ≤ |c q| * t^q.1 by positivity)).trans_eq
    rw [mul_pow]
    ring
  have v := Finset.abs_sum_le_sum_abs f (S.erase p)
  rw [eq,abs_neg] at v
  have u := (lead.trans v).trans (Finset.sum_le_sum (fun q _ => rest q))
  rw [← Finset.sum_mul] at u
  exact (not_lt_of_ge (le_of_mul_le_mul_right u (Real.rpow_pos_of_pos ht _))) lt

/-- The variation at max distance at most t inside the open cube of radius r
is at most b. -/
def AtScale (f : ℝ → ℝ → ℝ → ℝ) (r t b : ℝ) : Prop :=
  ∀ x y z u v w : ℝ, |x| < r → |y| < r → |z| < r →
    |u| < r → |v| < r → |w| < r →
    |x-u| ≤ t → |y-v| ≤ t → |z-w| ≤ t → |f x y z - f u v w| ≤ b

-- Clamp the distance bound to a/2 after shrinking the cube to radius ≤ a/4.
private theorem smaller {f : ℝ → ℝ → ℝ → ℝ} {r a β : ℝ}
    (ha : 0 < a) (hb : 0 < β)
    (h : ∀ t : ℝ, 0 < t → t < a → AtScale f r t (t^β)) :
    OnCube f (min r (a/4)) 1 β := by
  intro x y z u v w δ hx hy hz hu hv hw dx dy dz
  rcases ((abs_nonneg _).trans dx).eq_or_lt with hd|hd
  · subst δ
    have x' := sub_eq_zero.mp (abs_nonpos_iff.mp dx)
    have y' := sub_eq_zero.mp (abs_nonpos_iff.mp dy)
    have z' := sub_eq_zero.mp (abs_nonpos_iff.mp dz)
    rw [x',y',z',sub_self,abs_zero]
    positivity
  let t := min δ (a/2)
  have ht : 0 < t := lt_min hd (by linarith)
  have tu : t < a := (min_le_right _ _).trans_lt (by linarith)
  have aux (i j : ℝ) (hi : |i| < min r (a/4)) (hj : |j| < min r (a/4))
      (d : |i-j| ≤ δ) : |i-j| ≤ t := by
    have e := abs_sub i j
    exact le_min d (by linarith only [e, (lt_min_iff.mp hi).2,(lt_min_iff.mp hj).2])
  rw [one_mul]
  exact (h t ht tu x y z u v w (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1
     (lt_min_iff.mp hz).1 (lt_min_iff.mp hu).1 (lt_min_iff.mp hv).1 (lt_min_iff.mp hw).1
     (aux x u hx hu dx) (aux y v hy hv dy) (aux z w hz hw dz)).trans
     (Real.rpow_le_rpow ht.le (min_le_left _ _) hb.le)

/-- A solution cannot have a common nonnegative modulus of the endpoint order
whose graph satisfies a nonzero polynomial relation near zero. -/
theorem no_polynomial_modulus {A B C : ℝ → ℝ → ℝ → ℝ} {r K : ℝ} {W : ℝ → ℝ}
    (hr : 0 < r) (s : Solves A B C r)
    (graph : PolynomialGraph W)
    (bound : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ W t ∧ W t ≤ K*t^(2-Real.sqrt 3))
    (controls : ∀ᶠ t : ℝ in 𝓝[>] 0, AtScale A r t (W t) ∧
        AtScale B r t (W t) ∧ AtScale C r t (W t)) : False := by
  have hi : Irrational (2-Real.sqrt 3) := by
    simpa using (Nat.prime_three.irrational_sqrt.natCast_sub 2)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp := Real.sqrt_nonneg 3
  obtain ⟨β,hβ,_hlt,ev⟩ := improve_modulus hi (by nlinarith) graph bound
  have pos : 0 < β := sharp.1.1.trans hβ
  obtain ⟨a,ha,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (controls.and ev)
  change 0 < a at ha
  have local_pow (f : ℝ → ℝ → ℝ → ℝ) (sel : ∀ t, AtScale A r t (W t) ∧
        AtScale B r t (W t) ∧ AtScale C r t (W t) → AtScale f r t (W t)) :
      OnCube f (min r (a/4)) 1 β := by
    apply smaller ha pos
    intro t ht ht' x y z u v w hx hy hz hu hv hw dx dy dz
    obtain ⟨hc,le⟩ := sub (show t ∈ Set.Ioo 0 a from ⟨ht,ht'⟩)
    exact (sel t hc x y z u v w hx hy hz hu hv hw dx dy dz).trans le.le
  apply (not_le.mpr hβ)
  apply sharp.2
  refine ⟨pos, min r (a/4), 1, lt_min hr (by positivity), zero_le_one,
     A,B,C,?_,local_pow A (fun _ h => h.1),local_pow B (fun _ h => h.2.1),
     local_pow C (fun _ h => h.2.2)⟩
  intro x y z hx hy hz
  exact s _ _ _ (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1 (lt_min_iff.mp hz).1

end Division
#print axioms Division.improve_modulus
#print axioms Division.no_polynomial_modulus
