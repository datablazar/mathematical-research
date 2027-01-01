module
public import BlueSkies.CoverageNextPricing

/-! Every move forces a miss of total price at least one. The switch
inequality uses both orientations of each earlier and later pair. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {d q r m : ℕ} [NeZero d]

namespace Pricing
variable {J : Type} [Fintype J] (S : Pricing d J)

def forced (z : (Pattern.Play (Fin d ⊕ J) d)) : (Fin d ⊕ J) → Prop :=
  Sum.elim (fun i => S.word.charges z (.inl i) i)
    (fun j => S.word.charges z (.inr j) (S.c j) ∨ S.word.charges z (.inr j) (S.a j))

def anchors (z : (Pattern.Play (Fin d ⊕ J) d)) := ∑ i, S.b i * bit (S.forced z (.inl i))

def triples (z : (Pattern.Play (Fin d ⊕ J) d)) := ∑ t, S.w t * bit (S.forced z (.inr t))

theorem distinct (hd : 4 ≤ d) (j : J) : S.c j ≠ S.a j := by
  intro eq
  rcases S.adjacent j with e|e
  · exact succ_ne (by omega) _ (e.trans eq.symm)
  exact succ_ne (by omega) _ (e.trans eq)

theorem marked (z : (Pattern.Play (Fin d ⊕ J) d)) {i k : Fin d} (ne : i ≠ k)
    (hi : S.forced z (.inl i)) (hk : S.forced z (.inl k)) :
    S.b i + S.b k ≤ S.anchors z := by
  have le := sum_le_sum_of_subset_of_nonneg (subset_univ {i,k})
    (f:=fun u => S.b u * bit (S.forced z (.inl u)))
    (fun u _ _ => mul_nonneg (S.b_pos _).le (nn _))
  simpa [anchors,ne,hi,hk] using le

private theorem pay {u v w H : Prop} (hu : u → H) (hv : v → H) (hw : w → H)
    (uv : u → ¬v) (uw : u → ¬w) (vw : v → ¬w) :
    bit u + bit v + bit w ≤ bit H := by
  by_cases a : u
  · simp [a,uv a,uw a,hu a]
  by_cases b : v
  · simp [a,b,vw b,hv b]
  by_cases c : w
  · simp [a,b,c,hw c]
  simpa [a,b,c] using nn H

theorem vertex_cost (hd : 4 ≤ d) (z : (Pattern.Play (Fin d ⊕ J) d)) (k : Fin d)
    (hi : S.forced z (.inl k))
    (hc : ∀ t, S.c t=k → S.forced z (.inr t))
    (ha : ∀ t, S.a t=k → S.forced z (.inr t)) :
    1 ≤ S.anchors z + S.triples z := by
  have anchor : S.b k ≤ S.anchors z := by
    simpa [anchors,hi] using single_le_sum (f:=fun i => S.b i * bit (S.forced z (.inl i)))
      (fun i _ => mul_nonneg (S.b_pos _).le (nn _)) (mem_univ k)
  have pair : amount S.c S.w k + amount S.a S.w k ≤ S.triples z := by
    rw [amount,amount,←sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (S.w_pos _).le
    simpa using pay (hc t) (ha t) False.elim
      (fun a b => S.distinct hd t (a.trans b.symm)) (by simp) (by simp)
  exact (S.balance k).symm.le.trans (by linarith)

theorem midpoint_cost {i k : Fin d} (ne : i ≠ k) :
    let z : (Pattern.Play (Fin d ⊕ J) d) := .inr (.inl (i,k))
    1 ≤ S.anchors z + S.triples z := by
  intro z
  have anchors := S.marked z ne (show S.forced z (.inl i) from ⟨rfl,.inl rfl⟩)
    (show S.forced z (.inl k) from ⟨rfl,.inr rfl⟩)
  have pairs : amount S.c S.w i + amount S.c S.w k ≤ S.triples z := by
    rw [amount,amount,←sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (S.w_pos _).le
    have hi : S.c t=i → S.forced z (.inr t) := fun h => .inl ⟨rfl,.inl h⟩
    have hk : S.c t=k → S.forced z (.inr t) := fun h => .inl ⟨rfl,.inr h⟩
    simpa using pay hi hk False.elim (fun a b => ne (a.symm.trans b)) (by simp) (by simp)
  linarith [S.out_half i,S.out_half k]

theorem switch_cost (hd : 4 ≤ d) {j : J} {k : Fin d} (ne : S.c j ≠ k) :
    let z : (Pattern.Play (Fin d ⊕ J) d) := .inr (.inr (.inr j,k))
    1 ≤ S.anchors z + S.triples z := by
  intro z
  have anchors := S.marked z ne
    (show S.forced z (.inl (S.c j)) from .inr ⟨rfl,rfl,S.initial _ _⟩)
    (show S.forced z (.inl k) from .inl ⟨rfl,.inl rfl⟩)
  have pairs :
      (∑ t, S.w t * bit (S.c t=S.c j ∧ S.before t j)) +
      (∑ t, S.w t * bit (S.c t=k)) +
      (∑ t, S.w t * bit (S.a t=k ∧ S.before j t)) ≤ S.triples z := by
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [←mul_add,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (S.w_pos _).le
    apply pay
    · exact fun h => .inl (.inr ⟨h.1,rfl,h.2⟩)
    · exact fun h => .inl (.inl ⟨h,.inl rfl⟩)
    · exact fun h => .inr (.inl ⟨h.1,.inr h.2⟩)
    · exact fun a b => ne (a.1.symm.trans b)
    · exact fun a b => lt_asymm a.2 b.2
    exact fun a b => S.distinct hd t (a.trans b.1.symm)
  have low := S.earlier j
  have high := S.later j k
  unfold amount at high
  unfold before at pairs
  linarith only [low,high,pairs,anchors]

theorem priced (hd : 4 ≤ d) {z : (Pattern.Play (Fin d ⊕ J) d)} (legal : S.word.legal z) :
    1 ≤ ∑ x, S.price x * bit (S.forced z x) := by
  rw [Fintype.sum_sum_type]
  change 1 ≤ S.anchors z + S.triples z
  rcases z with k|⟨i,k⟩|⟨i|j,k⟩
  · exact S.vertex_cost hd _ k rfl (fun _ h => .inl h) (fun _ h => .inr h)
  · exact S.midpoint_cost (ne_of_lt legal)
  · exact S.vertex_cost hd _ k (.inl ⟨rfl,.inl rfl⟩)
      (fun _ h => .inl (.inl ⟨h,.inr (S.initial _ _)⟩))
      (fun _ h => .inr (.inl ⟨h,.inr (S.initial _ _)⟩))
  exact S.switch_cost hd legal

end Pricing

theorem Schedule.priced (S : Schedule d q r) (hd : 4 ≤ d) {z : Pattern.Play S.Row d}
    (legal : S.word.legal z) :
    1 ≤ ∑ x, S.price x * bit (S.pricing.forced z x) := S.pricing.priced hd legal

end BlueSkies.CoverageScales.Triples
