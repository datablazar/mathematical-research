module
public import Mathlib.Topology.Sion
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Normalised finite packing duality, including attainment on the probability
simplex. The only minimax input is Mathlib's Sion theorem. -/
@[expose] public section

namespace BlueSkies.Duality

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Keeping distributions in a linear space permits direct use of Sion. -/
def simplex (K : Type*) [Fintype K] : Set (K → ℝ) :=
  {p | (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1}

theorem point_mem [DecidableEq I] (i : I) :
    (fun k => if i = k then 1 else 0) ∈ simplex I := by
  exact ⟨fun k => by by_cases h : i = k <;> simp [h], by simp⟩

theorem convex_simplex (K : Type*) [Fintype K] : Convex ℝ (simplex K) := by
  intro p hp q hq a b ha hb h
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hp.1 k)) (mul_nonneg hb (hq.1 k)),?_⟩
  simpa only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
    ← Finset.mul_sum,hp.2,hq.2,mul_one] using h

theorem compact_simplex (K : Type*) [Fintype K] : IsCompact (simplex K) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : K → ℝ)) (b := 1))
  · have e : simplex K = {p | (0 : K → ℝ) ≤ p} ∩ {p | (∑ k, p k) = 1} := rfl
    rw [e]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro p hp
    refine ⟨hp.1, fun k => ?_⟩
    change p k ≤ 1
    exact (Finset.single_le_sum (f := p) (fun j _ => hp.1 j) (Finset.mem_univ k)).trans_eq hp.2

noncomputable def value (M : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) : ℝ :=
  ∑ i, p i * (∑ j, q j * M i j)

theorem swap (M : I → J → ℝ) (p : I → ℝ) (q : J → ℝ) :
    value M p q = value (fun j i => M i j) q p := by
  simp only [value,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

theorem mix (M : I → J → ℝ) (p r : I → ℝ) (q : J → ℝ) (a b : ℝ) :
    value M (a • p + b • r) q = a * value M p q + b * value M r q := by
  simp only [value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
             Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem simplex_minimax [Nonempty I] [Nonempty J] (M : I → J → ℝ) :
    ∃ p ∈ simplex I, ∃ q ∈ simplex J,
      ∀ j i, (∑ l, p l * M l j) ≤ ∑ k, q k * M i k := by
  classical
  have nx : (simplex I).Nonempty := ⟨_, point_mem (Classical.arbitrary I)⟩
  have ny : (simplex J).Nonempty := ⟨_, point_mem (Classical.arbitrary J)⟩
  have cy (q : J → ℝ) (_ : q ∈ simplex J) :
      QuasiconvexOn ℝ (simplex I) fun p => value M p q := by
    apply ConvexOn.quasiconvexOn
    exact ⟨convex_simplex _,fun p _ r _ a b _ _ _ => (mix M p r q a b).le⟩
  have cx (p : I → ℝ) (_ : p ∈ simplex I) :
      QuasiconcaveOn ℝ (simplex J) fun q => value M p q := by
    apply ConcaveOn.quasiconcaveOn
    refine ⟨convex_simplex _,fun q _ r _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    rw [swap M p,swap M p,swap M p,mix]
  obtain ⟨p,hp,q,hq,h⟩ := Sion.exists_isSaddlePointOn (f := value M)
    nx (convex_simplex _) (compact_simplex _)
    (fun _ _ => ContinuousOn.lowerSemicontinuousOn (by unfold value; fun_prop)) cy
    (convex_simplex _) ny (compact_simplex _)
    (fun _ _ => ContinuousOn.upperSemicontinuousOn (by unfold value; fun_prop)) cx
  refine ⟨p,hp,q,hq,?_⟩
  intro j i
  simpa [value,ite_mul] using h _ (point_mem i) _ (point_mem j)

def Feasible (A : I → J → ℝ) (cap : J → ℝ) (L : ℝ) : Prop :=
  ∃ p ∈ simplex I, ∀ j, (∑ i, p i * A i j) ≤ L * cap j

def Prices (A : I → J → ℝ) (q : J → ℝ) : Prop :=
  (∀ j, 0 ≤ q j) ∧ ∀ i, 1 ≤ ∑ j, q j * A i j

theorem weak {A : I → J → ℝ} {cap q : J → ℝ} {L : ℝ}
    (hp : Feasible A cap L) (hq : Prices A q) :
    1 ≤ L * ∑ j, q j * cap j := by
  obtain ⟨p,⟨p0,p1⟩,pc⟩ := hp
  calc
    1 = ∑ i, p i := p1.symm
    _ ≤ value A p q := Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (p0 i) (hq.2 i)
    _ = _ := swap A p q
    _ ≤ ∑ j, q j * (L * cap j) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pc j) (hq.1 j)
    _ = _ := by simp only [Finset.mul_sum,mul_left_comm]

theorem duality [Nonempty I] [Nonempty J] {A : I → J → ℝ} {cap : J → ℝ} {L : ℝ}
    (hc : ∀ j, 0 < cap j) (hl : 0 ≤ L) :
    Feasible A cap L ↔ ∀ q, Prices A q → 1 ≤ L * ∑ j, q j * cap j := by
  refine ⟨fun h q hq => weak h hq, ?_⟩
  intro h
  let M := fun i j => A i j / cap j
  obtain ⟨p,hp,q,hq,hij⟩ := simplex_minimax M
  refine ⟨p,hp,fun j => ?_⟩
  let t := ∑ i, p i * M i j
  suffices htle : t ≤ L by
    apply (div_le_iff₀ (hc j)).mp
    simpa only [t,M,div_eq_mul_inv,Finset.sum_mul,mul_assoc] using htle
  by_contra! ht
  have ht0 := hl.trans_lt ht
  let w := fun k => q k / cap k / t
  have hw : Prices A w := by
    refine ⟨fun k => div_nonneg (div_nonneg (hq.1 k) (hc k).le) ht0.le, fun i => ?_⟩
    calc
      1 = t * t⁻¹ := (mul_inv_cancel₀ ht0.ne').symm
      _ ≤ (∑ k, q k * M i k) * t⁻¹ :=
        mul_le_mul_of_nonneg_right (hij j i) (inv_nonneg.mpr ht0.le)
      _ = _ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by unfold w M; ring
  have hw1 : ∑ k, w k * cap k = 1 / t := by
    rw [← hq.2,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by unfold w; have hck := hc k; field_simp
  have he := h w hw
  rw [hw1,← mul_div_assoc,mul_one] at he
  exact (not_le.mpr ht) ((one_le_div ht0).mp he)

end BlueSkies.Duality
