module
public import BlueSkies.CoverageNextJobs

/-! A common pricing certificate for the balanced schedules and the
odd path. It allows unequal weights on consecutive edges. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {d q r m : ℕ} [NeZero d] {J : Type} [Fintype J]

def orderedWord (c : J → Fin d) (key : J → ℝ) : Pattern.Word (Fin d ⊕ J) d :=
  ⟨(Pattern.ranks (Sum.elim (fun _ => 0) key)).choose, Sum.elim id c⟩

def precedes (c : J → Fin d) (key : J → ℝ) (t j : J) :=
  (orderedWord c key).rank (.inr t) < (orderedWord c key).rank (.inr j)

def amount (c : J → Fin d) (w : J → ℝ) (i : Fin d) := ∑ t, w t * bit (c t=i)

structure Pricing (d : ℕ) [NeZero d] (J : Type) [Fintype J] where
  c : J → Fin d
  a : J → Fin d
  b : Fin d → ℝ
  w : J → ℝ
  key : J → ℝ
  adjacent : ∀ j, c j+1=a j ∨ a j+1=c j
  b_pos : ∀ i, 0 < b i
  w_pos : ∀ j, 0 < w j
  key_pos : ∀ j, 0 < key j
  balance : ∀ i, b i + amount c w i + amount a w i = 1
  out_half : ∀ i, 1/2 ≤ b i + amount c w i
  earlier : ∀ j, key j ≤ b (c j) + ∑ t, w t * bit (c t=c j ∧ precedes c key t j)
  later : ∀ j k, 1 - key j ≤ b k + amount c w k +
    ∑ t, w t * bit (a t=k ∧ precedes c key j t)

namespace Pricing
variable (S : Pricing d J)

def word := orderedWord S.c S.key

def price : Fin d ⊕ J → ℝ := Sum.elim S.b S.w

def before := precedes S.c S.key

theorem price_pos (x : Fin d ⊕ J) : 0 < S.price x := by
  rcases x with i|j
  · exact S.b_pos _
  exact S.w_pos _

theorem initial (i : Fin d) (j : J) : S.word.rank (.inl i) < S.word.rank (.inr j) :=
  lt_of_not_ge fun e => (S.key_pos j).not_ge
    ((Pattern.ranks (Sum.elim (fun _ : Fin d => 0) S.key)).choose_spec _ _ e)

theorem sum_price : 2*(∑ i, S.b i) + 3*(∑ j, S.w j) = 2*(d:ℝ)-∑ j, S.w j := by
  have sum (c : J → Fin d) : ∑ i, amount c S.w i = ∑ j, S.w j := by
    unfold amount
    rw [sum_comm]
    simp [bit,mul_ite]
  have all := sum_congr (s₁:=univ) rfl (fun i _ => S.balance i)
  simp only [sum_add_distrib,sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at all
  linarith only [all]

end Pricing

namespace Schedule
variable (S : Schedule d q r)

def pricing : Pricing d S.Job where
  c := S.c
  a := S.a
  b := S.b
  w := S.w
  key := S.key
  adjacent := S.adjacent
  b_pos := S.b_pos
  w_pos := S.w_pos
  key_pos := S.key_pos
  balance := fun i => by unfold amount; rw [S.pay_out,S.pay_in]; exact S.price_balance i
  out_half := fun i => by unfold amount; rw [S.pay_out]; exact S.out_half i
  earlier := S.earlier
  later := S.later

end Schedule

end BlueSkies.CoverageScales.Triples
