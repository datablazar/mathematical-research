module
public import BlueSkies.CoverageScalesPrice

/-! Finite interval tables, realised miss patterns and the passage from
price-dependent assignments to one simultaneous law by minimax. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {V J X : Type} [Fintype J] [Fintype X] {L : ℝ}

/-- No finiteness or topology of the set of assignments is required. -/
theorem by_prices [Nonempty V] [Nonempty J] (P : V → J → Prop) (μ : Law X)
    (hc : ∀ q ∈ simplex J, ∃ v : X → V, (∑ x, μ.p x * ∑ j, q j * bit (P (v x) j)) ≤ L) :
    ∃ (I : Type) (_ : Fintype I) (ν : Law I) (v : I → V),
      ∀ j, prob ν (fun i => P (v i) j) ≤ L := by
  let I := {A : Finset J // ∃ v, ∀ j, j ∈ A ↔ P v j}
  let pat (v : V) : I :=
    ⟨univ.filter (P v),v,fun j => by simp⟩
  have : Nonempty I := ⟨pat (Classical.arbitrary _)⟩
  let cost (i : I) (j : J) := bit (j ∈ i.val)
  obtain ⟨p,hp,q,hq,he⟩ := simplex_minimax cost
  obtain ⟨v,hv⟩ := hc q hq
  choose u hu using fun i : I => i.property
  refine ⟨I,inferInstance,⟨p,hp⟩,u,fun j => ?_⟩
  have h (x : X) : (∑ i, p i * cost i j) ≤ ∑ k, q k * bit (P (v x) k) := by
    simpa [cost,pat] using he j (pat (v x))
  have e := (mean_const μ _).symm.le.trans ((Laws.compare μ h).trans hv)
  simpa only [prob,cost,hu] using e

structure Table (R : Type) (d : ℕ) where
  E : R → Finset (Fin d)
  l : R → Fin d → ℝ
  u : R → Fin d → ℝ
  ok : ∀ r i, i ∈ E r → l r i ≤ u r i

variable {R : Type} {d : ℕ}

namespace Table

def inside (B : Table R d) (r : R) (i : Fin d) (z : ℝ) (y : Fin d → ℝ) :=
  B.l r i ≤ z-y i ∧ z-y i ≤ B.u r i

def miss (B : Table R d) (r : R) (i : Fin d) (z : ℝ) (y : Fin d → ℝ) :=
  i ∈ B.E r ∧ ¬ B.inside r i z y

def Local (B : Table R d) : Prop :=
  ∀ c : Fin d, ∃ (z : R → ℝ) (y : Fin d → ℝ),
    ∀ r i, i ∈ B.E r → i ≠ c → B.inside r i (z r) y

def Fit (B : Table R d) : Prop :=
  ∃ (z : R → ℝ) (y : Fin d → ℝ), ∀ r i, i ∈ B.E r → B.inside r i (z r) y

def Admits (B : Table R d) (L : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (ν : Law I) (z : I → R → ℝ) (y : I → Fin d → ℝ),
    ∀ r i, prob ν (fun x => B.miss r i (z x r) (y x)) ≤ L

def cost (B : Table R d) (r : R) (q : Fin d → ℝ) (z : ℝ) (y : Fin d → ℝ) :=
  ∑ i, q i * bit (B.miss r i z y)

theorem intersect (B : Table R d) (r : R) (keep : Fin d → Prop) (y : Fin d → ℝ)
    (hc : ∀ i, keep i → ∀ j, keep j → B.l r i + y i ≤ B.u r j + y j) :
    ∃ z : ℝ, ∀ i, keep i → B.inside r i z y := by
  let A := univ.filter keep
  by_cases ha : A.Nonempty
  case neg => exact ⟨0,fun i hi => (ha ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩).elim⟩
  obtain ⟨k,hk,hm⟩ := exists_max_image A (fun i => B.l r i + y i) ha
  exact ⟨B.l r k + y k,fun i hi =>
    ⟨le_sub_iff_add_le.mpr (hm i (mem_filter.mpr ⟨mem_univ _,hi⟩)),
      sub_le_iff_le_add.mpr (hc k (mem_filter.mp hk).2 i hi)⟩⟩

theorem fit_admits {B : Table R d} (hb : B.Fit) (hl : 0 ≤ L) : B.Admits L := by
  obtain ⟨z,y,h⟩ := hb
  refine ⟨Unit,inferInstance,⟨fun _ => 1,by constructor <;> simp⟩,fun _ => z,fun _ => y,?_⟩
  intro r i
  have he : ¬ B.miss r i (z r) y := fun ⟨hi,hn⟩ => hn (h r i hi)
  simpa only [prob,no he,mul_zero,sum_const_zero] using hl

/-- A single omitted cell costs at most its price. -/
theorem omit_cost (B : Table R d) (r : R) (q : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i)
    (z : ℝ) (y : Fin d → ℝ) (k : Fin d)
    (hc : ∀ i, i ∈ B.E r → i ≠ k → B.inside r i z y) : B.cost r q z y ≤ q k := by
  unfold cost
  rw [sum_eq_single k]
  · exact mul_le_of_le_one_right (hq k) (unit_bound _)
  · intro i _ hne
    have he : ¬ B.miss r i z y := fun ⟨hi,hn⟩ => hn (hc i hi hne)
    rw [no he,mul_zero]
  · simp

/-- The same column draws can be used in all rows. The row parameters
may depend on prices before minimax. -/
theorem assemble [Fintype R] [Nonempty R] [NeZero d] (B : Table R d)
    (μ : Law X) (y : X → Fin d → ℝ)
    (hc : ∀ r (q : Fin d → ℝ), (∀ i, 0 ≤ q i) →
      ∃ z : X → ℝ, (∑ x, μ.p x * B.cost r q (z x) (y x)) ≤ L * ∑ i, q i) :
    B.Admits L := by
  let P (v : (R → ℝ) × (Fin d → ℝ)) (e : R × Fin d) :=
    B.miss e.1 e.2 (v.1 e.1) v.2
  suffices ∃ (I : Type) (_ : Fintype I) (ν : Law I) (v : I → (R → ℝ) × (Fin d → ℝ)),
      ∀ j, prob ν (fun i => P (v i) j) ≤ L by
    obtain ⟨I,inst,ν,v,hv⟩ := this
    exact ⟨I,inst,ν,fun i => (v i).1,fun i => (v i).2,fun r i => hv (r,i)⟩
  apply by_prices P μ
  intro q hq
  choose z hz using fun r => hc r (fun i => q (r,i)) (fun i => hq.1 (r,i))
  refine ⟨fun x => (fun r => z r x,y x),?_⟩
  calc
    _ = ∑ r, ∑ x, μ.p x * B.cost r (fun i => q (r,i)) (z r x) (y x) := by
      simp only [Fintype.sum_prod_type,P,cost,mul_sum]
      rw [sum_comm]
    _ ≤ ∑ r, L * ∑ i, q (r,i) := sum_le_sum fun r _ => hz r
    _ = L := by rw [← mul_sum,← Fintype.sum_prod_type q,hq.2,mul_one]

end Table
end BlueSkies.CoverageScales
