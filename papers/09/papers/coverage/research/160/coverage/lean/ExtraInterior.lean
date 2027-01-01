module
public import ExtraFork

/-! A near-optimal solution cannot change its local order along the simple
part of the strip. A first-first edge has mass 1/2, and a last-last edge
would have endpoint totals summing to one. Both cost too much. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]
variable {c a : J → Fin d} {v : J → ℝ}

/-- The two prefixes at a degree-two vertex, and the strict bounds needed
to exclude both kinds of reversal. -/
theorem interior (h : Near c a v) (s : Strip c a)
    (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < d) :
    v (s.j (i+1)) < 1/2 ∧ 1/2 < v (s.j i) + v (s.j (i+1)) ∧
    prefixMass c a v (s.p i) (s.j i) =
      (if prior c a (s.p i) (s.j i) (s.j (i+1)) then 0 else v (s.j (i+1))) ∧
    prefixMass c a v (s.p i) (s.j (i+1)) =
      (if prior c a (s.p i) (s.j i) (s.j (i+1)) then v (s.j i) else 0) := by
  have pair := s.inner i lo hi
  have low := s.low i lo hi
  have ne : s.j i ≠ s.j (i+1) := by
    intro eq
    have card := h.toFrame.card (s.p i)
    rw [pair,low,eq] at card
    simp at card
  have cost : deficit c a v (s.p i) < 1/50 :=
    lt_of_le_of_lt (single_le_sum (f := deficit c a v)
      (fun z _ => deficit_nn c a v z) (mem_univ _)) h.small
  rw [h.toFrame.local_error, pair, low, sum_pair ne, sum_pair ne] at cost
  unfold f unitPrice at cost
  push_cast at cost
  have na := sq_nonneg (v (s.j i) - 1/3)
  have nb := sq_nonneg (v (s.j (i+1)) - 1/3)
  have nt := sq_nonneg (v (s.j i) + v (s.j (i+1)) - 2/3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! bad
    nlinarith only [cost,na,nt,bad,sq_nonneg (v (s.j (i+1))-1/2)]
  · by_contra! bad
    nlinarith only [cost,na,nb,bad,sq_nonneg (v (s.j i)+v (s.j (i+1))-1/2)]
  · have rev := h.toFrame.reverse (i:=s.p i) (by simp [pair]) (by simp [pair]) ne
    simp [prefixMass,pair,sum_pair ne,h.toFrame.irref,rev]
  · simp [prefixMass,pair,sum_pair ne,h.toFrame.irref]

theorem adjacent_saving (h : Near c a v) (s : Strip c a)
    (i : ℕ) (lo : 1 ≤ i) (hi : i+1 < d) :
    2*v (s.j (i+1)) + prefixMass c a v (s.p i) (s.j (i+1)) +
      prefixMass c a v (s.p (i+1)) (s.j (i+1)) = 1 := by
  apply saving_at h
  · intro eq
    have same := s.perm.injective (a₁:=⟨i,by omega⟩) (a₂:=⟨i+1,hi⟩) eq
    exact (show i ≠ i+1 by omega) (congrArg Fin.val same)
  · simp [s.inner i lo hi]
  · by_cases last : i+1 = d-1
    · simp [last,s.finish]
    simp [s.inner (i+1) (by omega) (by omega)]

theorem consistent (h : Near c a v) (s : Strip c a)
    (i : ℕ) (lo : 1 ≤ i) (hi : i+2 < d) :
    prior c a (s.p i) (s.j i) (s.j (i+1)) ↔
    prior c a (s.p (i+1)) (s.j (i+1)) (s.j (i+2)) := by
  obtain ⟨lt,left,_,before⟩ := interior h s i lo (by omega)
  obtain ⟨_,right,after,_⟩ := interior h s (i+1) (by omega) hi
  have eq := adjacent_saving h s i lo (by omega)
  rw [before,after] at eq
  constructor
  · intro left_order
    by_contra right_order
    rw [ite_eq_left left_order,ite_eq_right right_order] at eq
    linarith only [left,right,eq]
  · intro right_order
    by_contra left_order
    rw [ite_eq_right left_order,ite_eq_left right_order] at eq
    linarith only [lt,eq]

end BlueSkies.CoverageScales.Triples.Extra
