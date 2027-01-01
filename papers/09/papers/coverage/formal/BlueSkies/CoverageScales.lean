module
public import BlueSkies.Laws
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.GeomSum

/-! The normalised cycle problem for any number of columns. The primal
and dual use the same geometric weights in opposite orders. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ}

structure Size (d w a : ℕ) : Prop where
  dim : 3 ≤ d
  lower : 2 ≤ a
  shape : (w = a+1 ∧ w < d) ∨ (w = a ∧ a = d)

theorem Size.bounds (s : Size d w a) : a ≤ w ∧ w ≤ d ∧ w ≤ a+1 := by
  rcases s.shape with h | h <;> omega

def W (a : ℕ) (i : Fin M) : ℝ := ((a:ℝ)-1)^i.val
def Z (a M : ℕ) : ℝ := ∑ i : Fin M, W a i
def H (a M : ℕ) : ℝ := ((a:ℝ)-2)*Z a M + 1
def T (a M : ℕ) : ℝ := a * Z a M + H a M
def D (d w a M : ℕ) : ℝ := d * (w * Z a M + 2 * H a M)
def rate (d w a M : ℕ) : ℝ := T a M / D d w a M
def U (w a M : ℕ) : ℝ := 2*((w:ℝ)-a)*Z a M + 2 * H a M
def V (w a : ℕ) : ℝ := 2*(a:ℝ)-w

theorem W_pos (ha : 2 ≤ a) (i : Fin M) : 0 < W a i := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast ha
  exact pow_pos (by linarith) _

theorem Z_nonneg (ha : 2 ≤ a) : 0 ≤ Z a M :=
  sum_nonneg fun i _ => (W_pos ha i).le

theorem H_pos (ha : 2 ≤ a) : 0 < H a M := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h) (Z_nonneg ha)) one_pos

theorem D_pos (s : Size d w a) (M : ℕ) : 0 < D d w a M := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast s.dim
  exact mul_pos (by linarith) (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (Z_nonneg s.lower)) (mul_pos (by norm_num) (H_pos s.lower)))

theorem T_pos (ha : 2 ≤ a) : 0 < T a M :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (Z_nonneg ha)) (H_pos ha)

theorem U_nonneg (s : Size d w a) : 0 ≤ U w a M := by
  have h : (a:ℝ) ≤ w := by exact_mod_cast s.bounds.1
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (Z_nonneg s.lower))
    (mul_nonneg (by norm_num) (H_pos s.lower).le)

theorem V_nonneg (s : Size d w a) : 0 ≤ V w a := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast s.lower
  have e : (w:ℝ) ≤ a+1 := by exact_mod_cast s.bounds.2.2
  unfold V
  linarith

theorem Z_eq (a M : ℕ) :
    Z a M = ∑ i ∈ range M, ((a:ℝ)-1)^i :=
  Fin.sum_univ_eq_sum_range (fun i => ((a:ℝ)-1)^i) M

theorem W_balance (a : ℕ) (j : Fin M) :
    ((a:ℝ)-2)*(∑ i : Fin M, if i < j then W a i else 0) = W a j - 1 := by
  have he : (∑ i : Fin M, if i < j then W a i else 0) = Z a j.val := by
    rw [← sum_filter,Z_eq]
    refine sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun i _ => rfl)
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro i _ k _ e
      exact Fin.ext e
    · intro i hi
      have t := mem_range.mp hi
      exact ⟨⟨i,t.trans j.isLt⟩,mem_filter.mpr ⟨mem_univ _, t⟩,rfl⟩
  rw [he,Z_eq,show (a:ℝ)-2 = ((a:ℝ)-1)-1 by ring]
  exact mul_geom_sum _ _

/-- The middle level costs one, earlier levels at most a and later
levels at most two. This is the primal telescoping inequality. -/
theorem forward_bound (ha : 2 ≤ a) (j : Fin M) (c : Fin M → ℝ)
    (hl : ∀ i, i < j → c i ≤ a) (he : c j ≤ 1)
    (hr : ∀ i, j < i → c i ≤ 2) :
    (∑ i, W a i * c i) ≤ 2 * Z a M - 1 := by
  calc
    _ ≤ ∑ i, (2 * W a i + ((a:ℝ)-2)*(if i < j then W a i else 0) -
                     (if j = i then W a j else 0)) := by
      refine sum_le_sum fun i _ => ?_
      rcases lt_trichotomy i j with h|h|h
      · rw [ite_eq_left h,ite_eq_right h.ne']
        linarith [mul_le_mul_of_nonneg_left (hl i h) (W_pos ha i).le]
      · subst i
        rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl]
        linarith [mul_le_mul_of_nonneg_left he (W_pos ha j).le]
      · rw [ite_eq_right h.not_gt,ite_eq_right h.ne]
        linarith [mul_le_mul_of_nonneg_left (hr i h) (W_pos ha i).le]
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
        W_balance,Fintype.sum_ite_eq]
      unfold Z
      ring

def reverseIndex (M : ℕ) : Equiv.Perm (Fin M) :=
  ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩

theorem reverse_sum (f : Fin M → ℝ) : (∑ i : Fin M, f i.rev) = ∑ i, f i :=
  Equiv.sum_comp (reverseIndex M) f

/-- A second-largest coordinate singles out at most one exceptional
level. Reversing the weights recovers the dual telescoping inequality. -/
theorem backward_bound (ha : 2 ≤ a) (j : Fin M) (c : Fin M → ℝ)
    (hl : ∀ i, i < j → 2 ≤ c i) (he : 1 ≤ c j)
    (hr : ∀ i, j < i → a ≤ c i) :
    2 * Z a M - 1 ≤ ∑ i, W a i.rev * c i := by
  have hm : ((a:ℝ)-2)*(∑ i : Fin M, if i<j.rev then W a i else 0) =
      W a j.rev - 1 := W_balance a j.rev
  rw [← reverse_sum (fun i => W a i.rev * c i)]
  simp only [Fin.rev_rev]
  calc
    _ = ∑ i, (2 * W a i + ((a:ℝ)-2)*(if i < j.rev then W a i else 0) -
                     (if j.rev = i then W a j.rev else 0)) := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hm,Fintype.sum_ite_eq]
      unfold Z
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rcases lt_trichotomy i j.rev with hi|hi|hi
      · rw [ite_eq_left hi,ite_eq_right hi.ne']
        have e : j < i.rev := Fin.rev_lt_rev.mp (by simpa using hi)
        linarith [mul_le_mul_of_nonneg_left (hr _ e) (W_pos ha i).le]
      · subst i
        rw [ite_eq_right (lt_irrefl _),ite_eq_left rfl, Fin.rev_rev]
        linarith [mul_le_mul_of_nonneg_left he (W_pos ha j.rev).le]
      · rw [ite_eq_right hi.not_gt,ite_eq_right hi.ne]
        have e : i.rev < j := Fin.rev_lt_rev.mp (by simpa using hi)
        linarith [mul_le_mul_of_nonneg_left (hl _ e) (W_pos ha i).le]

variable [NeZero d]

def boundary (A : Finset (Fin d)) : Finset (Fin d) :=
  A ∪ A.image (fun i => i+1)

theorem in_boundary {A : Finset (Fin d)} {i : Fin d} (hi : i ∈ A) :
    i ∈ boundary A ∧ i+1 ∈ boundary A :=
  ⟨mem_union_left _ hi,mem_union_right _ (mem_image_of_mem _ hi)⟩

open scoped Fin.NatCast in
theorem closed_cycle {A : Finset (Fin d)} (hne : A.Nonempty)
    (h : ∀ i ∈ A, i+1 ∈ A) : A = univ := by
  obtain ⟨i,hi⟩ := hne
  have walk (n : ℕ) : i+(↑n : Fin d) ∈ A := by
    induction n with
    | zero => simpa using hi
    | succ n ih => simpa [← add_assoc] using h _ ih
  apply eq_univ_of_forall
  intro j
  simpa using walk (j-i).val

theorem boundary_growth {A : Finset (Fin d)} (hne : A.Nonempty) (hproper : A ≠ univ) :
    A.card + 1 ≤ (boundary A).card := by
  apply card_lt_card
  refine ⟨fun i hi => (in_boundary hi).1,fun h => ?_⟩
  exact hproper (closed_cycle hne (fun _ hi => h (in_boundary hi).2))

theorem boundary_all (d : ℕ) [NeZero d] :
    boundary (univ : Finset (Fin d)) = univ := by simp [boundary]

theorem boundary_two (hd : 3 ≤ d) {A : Finset (Fin d)} (hne : A.Nonempty) :
    2 ≤ (boundary A).card := by
  by_cases h : A = univ
  · rw [h,boundary_all,card_univ,Fintype.card_fin]
    omega
  · have := card_pos.mpr hne
    have := boundary_growth hne h
    omega

theorem edge_count (s : Size d w a) {A : Finset (Fin d)} (hne : A.Nonempty)
    (hw : (boundary A).card ≤ w) : A.card ≤ a := by
  rcases s.shape with h|h
  · by_cases hall : A = univ
    · rw [hall,boundary_all,card_univ,Fintype.card_fin] at hw
      omega
    have := boundary_growth hne hall
    omega
  · exact (card_le_univ _).trans (by rw [Fintype.card_fin,h.2])

end BlueSkies.CoverageScales
