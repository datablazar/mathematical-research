module
public import BlueSkies.CoverageScalesOptimum

/-! Layering finite prices turns the Hall cuts into an expected-price
bound. Together with finite minimax this avoids a flow construction. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {L : ℝ}

def above (q : I → ℝ) (t : ℝ) := univ.filter fun i => t ≤ q i

def dropPrice (p : I → ℝ) (m : ℝ) (i : I) := max (p i - m) 0

omit [Fintype I] in
theorem layer {p : I → ℝ} {m t : ℝ} (i : I) (ht : 0 < t) :
    t ≤ dropPrice p m i ↔ t + m ≤ p i := by
  rw [dropPrice,le_max_iff,or_iff_left ht.not_ge,le_sub_iff_add_le]

theorem charge {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (m : ℝ) :
    (∑ i, dropPrice q m i) + m*(above q m).card ≤ ∑ i, q i := by
  rw [above,← sum_boole,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold dropPrice
  split
  · rename_i h
    rw [max_eq_left (sub_nonneg.mpr h),mul_one,sub_add_cancel]
  · rename_i h
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),mul_zero,add_zero]
    exact hq i

theorem tail_aux (hl : 0 ≤ L) (n : ℕ) {p : X → ℝ} {q : I → ℝ}
    (hn : (univ.filter fun x => 0 < p x).card ≤ n)
    (hq : ∀ i, 0 ≤ q i)
    (ht : ∀ t : ℝ, 0 < t → prob μ (fun x => t ≤ p x) ≤ L*(above q t).card) :
    (∑ x, μ.p x * p x) ≤ L * ∑ i, q i := by
  induction n generalizing p q with
  | zero =>
    have hp (x : X) : p x ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge hn) (card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    exact (sum_nonpos (fun x _ => mul_nonpos_of_nonneg_of_nonpos (μ.ok.1 x) (hp x))).trans
      (mul_nonneg hl (sum_nonneg (fun i _ => hq i)))
  | succ n ih =>
    let A := univ.filter fun x => 0 < p x
    by_cases ha : A.Nonempty
    case neg => exact ih (by rw [show (univ.filter fun x => 0 < p x) = ∅ from
                                    not_nonempty_iff_eq_empty.mp ha,card_empty]; omega) hq ht
    obtain ⟨y,hy,hm⟩ := exists_min_image A p ha
    let m := p y
    have hp : 0 < m := (mem_filter.mp hy).2
    have small : (univ.filter fun x => 0 < dropPrice p m x).card ≤ n := by
      have sub : (univ.filter fun x => 0 < dropPrice p m x) ⊂ A := by
        constructor
        · intro x hx
          have e := (mem_filter.mp hx).2
          rw [dropPrice,lt_max_iff] at e
          exact mem_filter.mpr ⟨mem_univ _,hp.trans (sub_pos.mp (e.resolve_right (lt_irrefl _)))⟩
        · intro h
          have e := (mem_filter.mp (h hy)).2
          simp [dropPrice,m] at e
      exact Nat.le_of_lt_succ ((card_lt_card sub).trans_le hn)
    have lower : (∑ x, μ.p x * dropPrice p m x) ≤ L * ∑ i, dropPrice q m i := by
      refine ih small (fun i => le_max_right _ _) ?_
      intro t ht'
      have e : above (dropPrice q m) t = above q (t+m) := by
        ext i
        simp only [above,mem_filter,layer i ht']
      simp only [e,layer _ ht']
      exact ht _ (add_pos ht' hp)
    calc
      _ ≤ ∑ x, μ.p x * (dropPrice p m x + m * bit (m ≤ p x)) := by
        refine Laws.compare μ fun x => ?_
        by_cases h : 0 < p x
        · have ge : m ≤ p x := hm x (mem_filter.mpr ⟨mem_univ _,h⟩)
          rw [yes ge,mul_one,dropPrice,max_eq_left (sub_nonneg.mpr ge),sub_add_cancel]
        · exact (le_of_not_gt h).trans (add_nonneg (le_max_right _ _)
            (mul_nonneg hp.le (nn _)))
      _ = (∑ x, μ.p x * dropPrice p m x) + m * prob μ (fun x => m ≤ p x) := by
        simp only [prob,mul_add,sum_add_distrib,mul_sum,mul_left_comm]
      _ ≤ L*(∑ i, dropPrice q m i) + m*(L*(above q m).card) :=
        add_le_add lower (mul_le_mul_of_nonneg_left (ht m hp) hp.le)
      _ = L*((∑ i, dropPrice q m i) + m*(above q m).card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (charge hq m) hl

/-- Finite layer cake with arbitrary weights on the left and counting
measure on the right. The left side may even take negative values. -/
theorem tail_price (hl : 0 ≤ L) {p : X → ℝ} {q : I → ℝ} (hq : ∀ i, 0 ≤ q i)
    (ht : ∀ t : ℝ, 0 < t → prob μ (fun x => t ≤ p x) ≤ L*(above q t).card) :
    (∑ x, μ.p x * p x) ≤ L * ∑ i, q i := tail_aux hl _ le_rfl hq ht

variable {d : ℕ} [NeZero d] {f : X → Fin d → ℝ} {s : Fin d → ℝ}
    {J : Finset (Fin d)}

def expensive (J : Finset (Fin d)) (q : Fin d → ℝ) (t : ℝ) :=
  J.filter fun i => t ≤ q i ∧ t ≤ q (i+1)

theorem expensive_boundary (J : Finset (Fin d)) (q : Fin d → ℝ) (t : ℝ) :
    boundary (expensive J q t) ⊆ above q t := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩

/-- Charging the cheaper endpoint satisfies the expected price budget
if every positive charge is caused by a conflict of two expensive cells. -/
theorem hall_price (hl : 0 ≤ L) (he : Hall μ f J s L)
    {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i) {p : X → ℝ}
    (hp : ∀ x t, 0 < t → t ≤ p x → Hit (expensive J q t) s (f x)) :
    (∑ x, μ.p x * p x) ≤ L * ∑ i, q i := by
  apply tail_price hl hq
  intro t ht
  refine le_trans (Laws.mono μ fun x hx => hp x t ht hx) ?_
  refine (he _ (filter_subset _ J)).trans (mul_le_mul_of_nonneg_left ?_ hl)
  exact_mod_cast card_le_card (expensive_boundary J q t)

end BlueSkies.CoverageScales
