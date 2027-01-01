module
public import ExtraBase

/-! On the strip, count total mass at both endpoints of every edge. This
works for arbitrary real masses and does not require a choice of direction. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.Extra
open Finset Duality Laws Thin
open scoped Classical

variable {J : Type} [Fintype J] [LinearOrder J] {d : ℕ} [NeZero d]
variable {c a : J → Fin d}

/-- Group the doubled edge at zero and use the path order for the rest. -/
theorem strip_sum (hd : 5 ≤ d) (e : Frame c a) (s : Strip c a) (v : J → ℝ) :
    ∑ j, v j = ∑ i : Fin d, if i.val = 0 then v s.u + v s.w else v (s.j i.val) := by
  let T (i : Fin d) := if i.val = 0 then v s.u + v s.w else v (s.j i.val)
  have hub (p : Fin d) (j : J) (star_eq : star c a p = {s.u,s.w,j})
      (high : deg c a p = 3) : D c a v p = v s.u + v s.w + v j := by
    have card := (e.card p).trans high
    rw [star_eq] at card
    have hu : s.u ∉ ({s.w,j} : Finset J) := by
      intro h
      rw [insert_eq_of_mem h] at card
      have le : (#{s.w,j} : ℕ) ≤ 2 := card_le_two
      omega
    have hw : s.w ≠ j := by
      rw [card_insert_of_notMem hu] at card
      intro eq
      rw [eq] at card
      simp at card
    rw [←e.local_sum,star_eq,sum_insert hu,sum_pair hw,add_assoc]
  have incident (i : Fin d) : D c a v (s.p i.val) = T i + T (i+1) := by
    by_cases h : i.val+1 < d
    · have succ := Fin.val_add_one_of_lt' h
      by_cases start : i.val = 0
      · simp only [T,succ,start,Nat.zero_add,Nat.one_ne_zero,↓reduceIte]
        exact hub _ _ s.start s.high.1
      have pos : 1 ≤ i.val := by omega
      have inner := s.inner i.val pos h
      have ne : s.j i.val ≠ s.j (i.val+1) := by
        have card := (e.card _).trans (s.low i.val pos h)
        intro eq
        rw [inner,eq] at card
        simp at card
      rw [←e.local_sum,inner,sum_pair ne]
      unfold T
      rw [succ,ite_eq_right start,ite_eq_right (by omega : i.val+1 ≠ 0)]
    have last : i.val = d-1 := by omega
    have wrap : (i+1).val = 0 := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < d),
        show i.val+1=d by omega,Nat.mod_self]
    have nz : i.val ≠ 0 := by omega
    unfold T
    rw [ite_eq_right nz,ite_eq_left wrap,last,hub _ _ s.finish s.high.2,add_comm]
  have positions : ∑ i : Fin d, D c a v (s.p i.val) = ∑ i, D c a v i :=
    Equiv.sum_comp (Equiv.ofBijective _ s.perm) (D c a v)
  have shift : ∑ i, T (i+1) = ∑ i, T i :=
    Equiv.sum_comp (Equiv.addRight (1:Fin d)) T
  simp_rw [incident] at positions
  rw [sum_add_distrib,shift,sum_D] at positions
  change ∑ j, v j = ∑ i, T i
  linarith only [positions]

end BlueSkies.CoverageScales.Triples.Extra
