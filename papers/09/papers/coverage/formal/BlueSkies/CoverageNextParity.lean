module
public import BlueSkies.CoverageNextRows

/-! Equality cannot hold in an odd cycle with two degree classes and
positive minimum degree. Cut at adjacent positions of different degrees,
colour the resulting path and cancel the two contributions of each edge. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {J : Type} [Fintype J]
variable {d : ℕ} (c a : J → Fin d)

theorem ranked_sum (w : Fin d → ℝ) :
    ∑ i, (count c i:ℝ)*w i = ∑ j, w (c j) := by
  unfold count
  simp only [←sum_boole,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem incidence (w : Fin d → ℝ) :
    ∑ i, (deg c a i:ℝ)*w i = ∑ j, (w (c j) + w (a j)) := by
  simp only [deg,Nat.cast_add,add_mul,sum_add_distrib,ranked_sum]

variable [NeZero d]

def shade (g i : Fin d) : ℝ :=
  (if (i-g-1).val % 2 = 0 then (1:ℝ) else 0)*2-1

theorem opposite {g i : Fin d} (hd : 4 ≤ d) (h : i ≠ g) :
    shade g i + shade g (i+1) = 0 := by
  let u := i-g-1
  have next : u+1 = i-g := sub_add_cancel _ _
  have one : u.val+1 < d := by
    by_contra! e
    have full : u.val+1 = d := by omega
    have zero : u+1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < d by omega),
        full,Nat.mod_self,Fin.val_zero]
    exact h (sub_eq_zero.mp (next.symm.trans zero))
  have val : (i+1-g-1).val = (i-g-1).val + 1 := by
    rw [show i+1-g-1=i-g by abel,←next,add_sub_cancel_right]
    exact Fin.val_add_one_of_lt' one
  unfold shade
  rw [val]
  split_ifs <;> norm_num <;> omega

theorem split_even {g : Fin d} (h : ∑ i, shade g i = 0) : Even d := by
  simp only [shade,sum_sub_distrib,←sum_mul,sum_boole,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sub_eq_zero] at h
  let n := #{i | (i-g-1).val % 2 = 0}
  have e : n*2 = d := by exact_mod_cast h
  exact ⟨n,by omega⟩

theorem cut_even (hd : 4 ≤ d) (adj : ∀ j, c j+1 = a j ∨ a j+1 = c j)
    (regular : ∀ j, deg c a (c j) = deg c a (a j))
    (pos : ∀ i, 0 < deg c a i) {g : Fin d} (cut : deg c a g ≠ deg c a (g+1)) :
    Even d := by
  apply split_even (g:=g)
  let w := fun i => shade g i / (deg c a i:ℝ)
  have flip (i k : Fin d) (eq : i+1=k) (reg : deg c a i = deg c a k) :
      w i + w k = 0 := by
    subst k
    have ne : i ≠ g := by rintro rfl; exact cut reg
    simp only [w,reg,←add_div,opposite hd ne,zero_div]
  have lhs (i : Fin d) : (deg c a i:ℝ)*w i = shade g i :=
    mul_div_cancel₀ _ (by exact_mod_cast (pos i).ne')
  simp_rw [←lhs]
  rw [incidence]
  apply sum_eq_zero
  intro j _
  rcases adj j with e|e
  · exact flip _ _ e (regular j)
  rw [add_comm]
  exact flip _ _ e (regular j).symm

theorem equality_only (hd : 4 ≤ d) (adj : ∀ j, c j+1 = a j ∨ a j+1 = c j)
    {q r : ℕ} (hr : r < d) (size : 2*Fintype.card J = d*q+r)
    (balanced : ∀ i, deg c a i = q ∨ deg c a i = q+1)
    (regular : ∀ j, deg c a (c j) = deg c a (a j)) : Even d ∨ q=0 ∨ r=0 := by
  by_cases hq : q=0
  · exact .inr (.inl hq)
  by_cases cut : ∃ g, deg c a g ≠ deg c a (g+1)
  · obtain ⟨g,hg⟩ := cut
    exact .inl (cut_even c a hd adj regular (fun i => by rcases balanced i with h|h <;> omega) hg)
  push Not at cut
  let S := univ.filter fun i => deg c a i = deg c a 0
  have all : S = univ := by
    apply closed_cycle (show S.Nonempty from ⟨0,by simp [S]⟩)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(cut i).symm.trans (mem_filter.mp hi).2⟩
  have e (i : Fin d) : deg c a i = deg c a 0 :=
    (mem_filter.mp (show i ∈ S by rw [all]; exact mem_univ _)).2
  have eq := (deg_sum c a).trans size
  rw [sum_congr rfl (fun i _ => e i),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
  rcases balanced 0 with h|h
  · rw [h] at eq
    exact .inr (.inr (by omega))
  rw [h,mul_add,mul_one] at eq
  omega

end BlueSkies.CoverageScales.Triples
