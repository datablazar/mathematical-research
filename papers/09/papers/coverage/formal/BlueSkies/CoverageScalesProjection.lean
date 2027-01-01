module
public import BlueSkies.CoverageScalesAllocation

/-! Necessity via positive deficits. A conflict after projection
certifies an actual missed cell of the original assignment. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R X : Type} [Fintype X] {d : ℕ} [NeZero d] {B : Table R d} {L : ℝ}

omit [NeZero d] in
theorem union_price (μ : Law X) (A : X → Prop) (P : Fin d → X → Prop)
    (S : Finset (Fin d)) (h : ∀ x, A x → ∃ i ∈ S, P i x)
    (hp : ∀ i, prob μ (P i) ≤ L) : prob μ A ≤ L*S.card := by
  calc
    _ ≤ ∑ x, μ.p x * ∑ i ∈ S, bit (P i x) := by
      apply Laws.compare
      intro x
      by_cases hx : A x
      · obtain ⟨i,hi,e⟩ := h x hx
        rw [yes hx,← yes e]
        exact single_le_sum (f:=fun j => bit (P j x)) (fun _ _ => nn _) hi
      · rw [no hx]
        exact sum_nonneg fun _ _ => nn _
    _ = ∑ i ∈ S, prob μ (P i) := by simp only [prob,mul_sum]; rw [sum_comm]
    _ ≤ _ := by
      simpa only [nsmul_eq_mul,mul_comm] using
        sum_le_card_nsmul S (fun i => prob μ (P i)) L (fun i _ => hp i)

namespace Cycle
variable (C : Cycle B)

def deficit (y : Fin d → ℝ) (i : Fin d) := max (C.L i - diff y i) 0

def project (y : Fin d → ℝ) (i : Fin d) := C.deficit y i / ∑ k, C.deficit y k

theorem mass_le (y : Fin d → ℝ) : C.total ≤ ∑ i, C.deficit y i := by
  calc
    _ = ∑ i, (C.L i - diff y i) := by rw [sum_sub_distrib,sum_diff,sub_zero,total]
    _ ≤ _ := sum_le_sum fun _ _ => le_max_left _ _

theorem project_mem (y : Fin d → ℝ) : C.project y ∈ simplex (Fin d) := by
  have e : 0 < ∑ i, C.deficit y i := C.pos.trans_le (C.mass_le y)
  refine ⟨fun i => div_nonneg (le_max_right _ _) e.le,?_⟩
  rw [show (∑ i, C.project y i) = (∑ i, C.deficit y i) / ∑ k, C.deficit y k by
          simp only [project,sum_div],div_self e.ne']

theorem project_miss {r : R} {i : Fin d} (hi : i ∈ B.edges r)
    (z : ℝ) (y : Fin d → ℝ) (hv : C.slack r i < C.project y i) :
    B.miss r i z y ∨ B.miss r (i+1) z y := by
  obtain ⟨a,b⟩ := (B.edges_iff r i).mp hi
  by_contra e
  have p : B.inside r i z y := by_contra fun hn => e (.inl ⟨a,hn⟩)
  have q : B.inside r (i+1) z y := by_contra fun hn => e (.inr ⟨b,hn⟩)
  apply hv.not_ge
  rw [project,div_le_iff₀ (show 0 < ∑ k, C.deficit y k from C.pos.trans_le (C.mass_le y))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (C.mass_le y) (C.nonneg r i hi))
  rw [slack,div_mul_cancel₀ _ (show C.total ≠ 0 from C.pos.ne')]
  exact max_le (sub_le_sub_left (Table.weight_le p q) _) (sub_nonneg.mpr (C.bound r i hi))

theorem project_hall {μ : Law X} {z : X → R → ℝ} {y : X → Fin d → ℝ}
    (h : ∀ r i, prob μ (fun x => B.miss r i (z x r) (y x)) ≤ L) (r : R) :
    Hall μ (fun x => C.project (y x)) (B.edges r) (C.slack r) L := by
  intro A hA
  apply union_price μ _ (fun i x => B.miss r i (z x r) (y x)) _ _ (h r)
  rintro x ⟨i,hi,e⟩
  rcases C.project_miss (hA hi) (z x r) (y x) e with ha|hb
  · exact ⟨i,(in_boundary hi).1,ha⟩
  · exact ⟨i+1,(in_boundary hi).2,hb⟩

theorem simplex_test [Fintype R] (hl : 0 ≤ L) :
    B.Admits L ↔ ∃ (I : Type) (_ : Fintype I) (μ : Law I) (f : I → Fin d → ℝ),
      (∀ x, f x ∈ simplex (Fin d)) ∧ ∀ r, Hall μ f (B.edges r) (C.slack r) L := by
  constructor
  · rintro ⟨I,inst,μ,z,y,h⟩
    exact ⟨I,inst,μ,fun x => C.project (y x),fun x => C.project_mem (y x),C.project_hall h⟩
  · rintro ⟨I,inst,μ,f,hf,hh⟩
    exact C.allocate hl hf hh

end Cycle
end BlueSkies.CoverageScales
