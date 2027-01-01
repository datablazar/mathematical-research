module
public import BlueSkies.CoverageNextOddBound

/-! Dual prices for a family of disjoint directed paths. Sort by edge
weight. A switch can have at most one incoming edge at its second vertex. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

namespace Thin

variable {J : Type} [Fintype J] {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem amount_eq (c : J → Fin d) (w : J → ℝ) (inj : Function.Injective c) (j : J) :
    amount c w (c j) = w j := by
  simp [amount,inj.eq_iff,bit,mul_ite]

omit [NeZero d] in
theorem amount_zero (c : J → Fin d) (w : J → ℝ) (i : Fin d)
    (h : ¬ ∃ j, c j = i) : amount c w i = 0 := by
  push Not at h
  simp [amount,h]

structure Path (d : ℕ) [NeZero d] (J : Type) [Fintype J] where
  c : J → Fin d
  a : J → Fin d
  w : J → ℝ
  adj : ∀ j, c j + 1 = a j
  cinj : Function.Injective c
  ainj : Function.Injective a
  pos : ∀ j, 0 < w j
  half : ∀ j, w j ≤ 1/2
  node : ∀ j, 2*w j + amount a w (c j) = 1

namespace Path
variable (P : Path d J)

def b (i : Fin d) := 1-amount P.a P.w i - amount P.c P.w i

theorem sender (j : J) : P.b (P.c j) = P.w j := by
  rw [b,amount_eq _ _ P.cinj]
  linarith [P.node j]

theorem half_in (i : Fin d) : amount P.a P.w i ≤ 1/2 := by
  by_cases h : ∃ j, P.a j = i
  · obtain ⟨j,rfl⟩ := h
    rw [amount_eq _ _ P.ainj]
    exact P.half _
  rw [amount_zero _ _ _ h]
  norm_num

theorem positive (i : Fin d) : 0 < P.b i := by
  by_cases h : ∃ j, P.c j = i
  · obtain ⟨j,rfl⟩ := h
    rw [P.sender]
    exact P.pos _
  rw [b,amount_zero _ _ _ h]
  linarith [P.half_in i]

theorem earlier (j : J) :
    P.w j ≤ P.b (P.c j) + ∑ t, P.w t * bit (P.c t=P.c j ∧ precedes P.c P.w t j) := by
  rw [P.sender]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (P.pos _).le (nn _))

theorem later (j : J) (k : Fin d) :
    1-P.w j ≤ P.b k + amount P.c P.w k + ∑ t, P.w t * bit (P.a t=k ∧ precedes P.c P.w j t) := by
  have nn' : 0 ≤ ∑ t, P.w t * bit (P.a t=k ∧ precedes P.c P.w j t) :=
    sum_nonneg fun i _ => mul_nonneg (P.pos _).le (nn _)
  rw [b]
  by_cases h : ∃ t, P.a t=k
  case neg => rw [amount_zero _ _ _ h]; linarith [P.pos j]
  obtain ⟨t,rfl⟩ := h
  rw [amount_eq _ _ P.ainj]
  by_cases e : precedes P.c P.w j t
  · have u := single_le_sum (f:=fun x => P.w x * bit (P.a x=P.a t ∧ precedes P.c P.w j x))
      (fun x _ => mul_nonneg (P.pos _).le (nn _)) (mem_univ t)
    rw [yes ⟨rfl,e⟩,mul_one] at u
    linarith [P.pos j]
  have le : P.w t ≤ P.w j :=
    (Pattern.ranks (Sum.elim (fun _ : Fin d => 0) P.w)).choose_spec
      (.inr t) (.inr j) (le_of_not_gt e)
  linarith

def pricing : Pricing d J where
  c := P.c
  a := P.a
  b := P.b
  w := P.w
  key := P.w
  adjacent := fun j => .inl (P.adj j)
  b_pos := P.positive
  w_pos := P.pos
  key_pos := P.pos
  balance := fun _ => by unfold b; ring
  out_half := fun i => by unfold b; linarith [P.half_in i]
  earlier := P.earlier
  later := P.later

end Path

end Thin

end BlueSkies.CoverageScales.Triples
