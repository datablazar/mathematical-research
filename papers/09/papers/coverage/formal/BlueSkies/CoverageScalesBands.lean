module
public import BlueSkies.CoverageScalesLevels

/-! Positive-length intervals realising the extremal slacks. For the
deletion fit we compare left and right endpoints along the cut cycle. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} [NeZero d]

def base (d : ℕ) : ℝ := 1/(d:ℝ)

theorem base_sum (d : ℕ) [NeZero d] : (∑ _ : Fin d, base d) = 1 := by
  have e : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp [base,e]

theorem after_min (z : Fin d → ℝ) (i : Fin d)
    (hm : ∀ k, k ≠ i → z k ≤ z (k+1)) (j : Fin d) : z (i+1) ≤ z j := by
  let S := univ.filter fun k => z (i+1) ≤ z k
  have e : S = univ := by
    apply closed_cycle (A:=S) ⟨i+1,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases h : k = i
    · rw [h]
    exact (mem_filter.mp hk).2.trans (hm k h)
  exact (mem_filter.mp (show j ∈ S by rw [e]; exact mem_univ _)).2

/-- At deletion k we choose the column parameters with deficit eₖ.
This convention lets all rows use exactly the same parameters. -/
def Delete (k : Fin d) (y : Fin d → ℝ) := ∀ i, diff y i = base d - vertex k i

theorem deletion (hd : 3 ≤ d) (k : Fin d) : ∃ y, Delete k y := by
  apply integrate hd (v:=fun i => base d - vertex k i)
  rw [sum_sub_distrib,base_sum,(vertex_mem k).2,sub_self]

structure Band (d : ℕ) where
  l : Fin d → ℝ
  u : Fin d → ℝ

structure Realizes (J : Finset (Fin d)) (s : Fin d → ℝ) (p : Band d) : Prop where
  positive : ∀ i ∈ boundary J, p.l i < p.u i
  weight : ∀ i ∈ J, p.l i - p.u (i+1) = base d - s i
  fit : ∀ k y, Delete k y → ∃ z : ℝ, ∀ i ∈ boundary J, i ≠ k →
    p.l i ≤ z-y i ∧ z-y i ≤ p.u i

theorem realize_anchor (hd : 3 ≤ d) (c : Fin d) :
    ∃ p, Realizes {c} (fun _ => 0) p := by
  let p : Band d := ⟨fun i => if c=i then base d else -1,fun i => if c=i then 2 else 0⟩
  have ne := (succ_ne hd c).symm
  have e : base d < 2 := by
    have h : (3:ℝ) ≤ d := by exact_mod_cast hd
    rw [base,div_lt_iff₀ (show (0:ℝ) < d by linarith)]
    linarith
  refine ⟨p,?_,?_,?_⟩
  · intro i _
    simp only [p]
    split <;> linarith
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    simp [p,ne]
  · intro k y hy
    refine ⟨y (c+1),fun i hi hk => ?_⟩
    have h : i = c ∨ i = c+1 := by simpa [boundary] using hi
    rcases h with rfl|rfl
    · have h := hy i
      simp [diff,vertex,hk.symm] at h
      simp [p,h,e.le]
    · simp [p,ne]

omit [NeZero d] in
theorem jump_sum (hd : 3 ≤ d) (c : Fin d) (t : ℝ) :
    (∑ i, (1-hard t c i)) = 1 := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hn : (d:ℝ)-1 ≠ 0 := by linarith
  rw [← add_sum_erase _ _ (mem_univ c)]
  have e : ∀ i ∈ univ.erase c, 1-hard t c i = t/((d:ℝ)-1) := by
    intro i hi
    simp [hard,(mem_erase.mp hi).1.symm]
  rw [sum_congr rfl e,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one,
      mul_div_cancel₀ _ hn]
  simp [hard]

/-- Lift a list of slacks to endpoints using a cyclic integral. -/
theorem realize_slacks (hd : 3 ≤ d) (J : Finset (Fin d)) (s : Fin d → ℝ)
    (hs : ∀ i, s i ≤ 1) (hsum : (∑ i, (1-s i)) = 1)
    (hsep : ∀ i, 1 < s i + s (i+1)) :
    ∃ p, Realizes J s p := by
  have zero : (∑ i, (1-s (i+1) - base d)) = 0 := by
    rw [sum_sub_distrib,shift_sum (fun i => 1-s i),hsum,base_sum,sub_self]
  obtain ⟨l,hl⟩ := integrate hd zero
  let u (i : Fin d) := l i + (s (i-1) + s i - 1)
  have up (i : Fin d) : u (i+1) = l i + s i - base d := by
    have e := hl i
    unfold diff at e
    simp only [u,add_sub_cancel_right]
    linarith
  refine ⟨⟨l,u⟩,?_,?_,?_⟩
  · intro i _
    have e := hsep (i-1)
    rw [sub_add_cancel] at e
    change l i < u i
    unfold u
    linarith
  · intro i _
    change l i - u (i+1) = _
    rw [up]
    ring
  intro k y hy
  let z (i : Fin d) := l i + y i
  let v (i : Fin d) := u i + y i
  have inc (i : Fin d) : z (i+1) - z i = 1 - s (i+1) - vertex k i := by
    have e := hl i
    have f := hy i
    unfold diff at e f
    unfold z
    linarith
  have inc' (i : Fin d) : v (i+1) - v i = 1 - s (i-1) - vertex k i := by
    have f := hy i
    unfold diff at f
    unfold v
    rw [up]
    unfold u
    linarith
  have mx (i : Fin d) (_ : i ≠ k-1) (he : i ≠ k-1+1) : z i ≤ z (i+1) := by
    rw [sub_add_cancel] at he
    have e := inc i
    simp [vertex,he.symm] at e
    linarith [hs (i+1)]
  have mn (i : Fin d) (he : i ≠ k) : v i ≤ v (i+1) := by
    have e := inc' i
    simp [vertex,he.symm] at e
    linarith [hs (i-1)]
  have meet : z (k-1) = v (k+1) := by
    have hne : k ≠ k-1 := by
      have h := succ_ne hd (k-1)
      rwa [sub_add_cancel] at h
    have e := inc (k-1)
    simp [vertex,hne] at e
    have f := hy k
    simp [diff,vertex] at f
    unfold v
    rw [up]
    unfold z at e ⊢
    linarith
  refine ⟨z (k-1),fun i _ hi => ⟨?_,?_⟩⟩
  · exact le_sub_iff_add_le.mpr (cut_max z (k-1) mx i (by simpa using hi))
  · exact sub_le_iff_le_add.mpr (meet.le.trans (after_min v k mn i))

theorem realize_hard (sz : Size d w a) {h : Fin M → ℝ} (hs : Scales h)
    (j : Fin M) (c : Fin d) :
    ∃ p, Realizes (block a c) (hard (h j) c) p := by
  refine realize_slacks sz.dim _ _ ?_ (jump_sum sz.dim c (h j)) ?_
  · intro i
    exact (hard_bounds sz.dim (hs.pos j) (hs.half j) c i).2.trans
      (sub_le_self _ (base_estimates sz.dim (hs.pos j) (hs.half j)).1.le)
  · intro i
    exact hard_sep sz.dim (hs.pos j) (hs.half j) c i (i+1) (succ_ne sz.dim i).symm

end BlueSkies.CoverageScales
