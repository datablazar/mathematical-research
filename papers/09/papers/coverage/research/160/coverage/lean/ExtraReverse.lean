module
public import ExtraBase

/-! Reverse the traversal of a strip if the arriving single edge comes
second at each interior vertex. The local orders themselves stay fixed. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]
variable {c a : J → Fin d}

/-- Vertex indices begin at zero and single-edge indices at one. -/
def Strip.backwards (s : Strip c a) : Strip c a where
  p i := s.p (d-(i+1))
  j i := s.j (d-i)
  u := s.u
  w := s.w
  sep := s.sep
  perm := s.perm.comp Fin.rev_bijective
  start := s.finish
  finish := by
    rw [show d-(d-1+1) = 0 by omega,show d-(d-1) = 1 by have := NeZero.ne d; omega]
    exact s.start
  inner := by
    intro i hi lt
    rw [s.inner _ (by omega) (by omega),show d-(i+1)+1 = d-i by omega,pair_comm]
  high := by
    rw [show d-(d-1+1) = 0 by omega]
    exact s.high.symm
  low := fun i hi lt => s.low _ (by omega) (by omega)

/-- Consistency through the last inner position lets us choose which end to start at. -/
theorem orient (hd : 5 ≤ d) (s : Strip c a) (e : Frame c a)
    (consistent : ∀ i : ℕ, 1 ≤ i → i+2 < d →
      (prior c a (s.p i) (s.j i) (s.j (i+1)) ↔
       prior c a (s.p (i+1)) (s.j (i+1)) (s.j (i+2)))) :
    ∃ t : Strip c a, prior c a (t.p 1) (t.j 1) (t.j 2) := by
  by_cases start : prior c a (s.p 1) (s.j 1) (s.j 2)
  · exact ⟨s,start⟩
  have back (i : ℕ) (hi : 1 ≤ i) (lt : i+1 < d) :
      ¬ prior c a (s.p i) (s.j i) (s.j (i+1)) := by
    induction i, hi using Nat.le_induction with
    | base => exact start
    | succ i hi ih => exact (consistent i hi lt).not.mp (ih (by omega))
  have endpair : star c a (s.p (d-2)) = {s.j (d-2),s.j (d-1)} := by
    rw [s.inner _ (by omega) (by omega),show d-2+1 = d-1 by omega]
  have ne : s.j (d-2) ≠ s.j (d-1) := by
    intro eq
    have card := (e.card _).trans (s.low (d-2) (by omega) (by omega))
    rw [endpair,eq] at card
    simp at card
  refine ⟨s.backwards,?_⟩
  change prior c a (s.p (d-2)) (s.j (d-1)) (s.j (d-2))
  apply (e.reverse (by simp [endpair]) (by simp [endpair]) ne).mpr
  simpa only [show d-2+1 = d-1 by omega] using back (d-2) (by omega) (by omega)

end BlueSkies.CoverageScales.Triples.Extra
