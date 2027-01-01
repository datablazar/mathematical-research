module
public import BlueSkies.CoverageScalesBlocks

/-! For the hard rows, count actual conflicts at each scale. Bounds on
the two largest coordinates and reversed weights give the pointwise dual. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} {h : Fin M → ℝ} {x : Fin d → ℝ}

def losses (a : ℕ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ c, bit (Hit (block a c) (hard t c) x)

def fee (a : ℕ) (h : Fin M → ℝ) (x : Fin d → ℝ) : ℝ :=
  H a M * (∑ i, bit (0 < x i)) + ∑ j, W a j.rev * losses a (h j) x

theorem count_le {I : Type} [Fintype I] (P : I → Prop)
    (A : Finset I) (he : ∀ i ∈ A, P i) :
    (A.card:ℝ) ≤ ∑ i, bit (P i) := by
  calc
    _ = ∑ i ∈ A, bit (P i) := by
        rw [sum_congr rfl (show ∀ i ∈ A, bit (P i) = 1 from fun i hi => yes (he i hi))]
        simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _ => nn _)

theorem at_least_one {I : Type} [Fintype I] {P : I → Prop} (i : I)
    (hi : P i) : 1 ≤ ∑ u, bit (P u) := by
  simpa only [card_singleton,Nat.cast_one] using count_le P {i} (by simpa)

theorem at_least_two {I : Type} [Fintype I] {P : I → Prop} (i k : I)
    (hne : i ≠ k) (hi : P i) (hk : P k) : 2 ≤ ∑ u, bit (P u) := by
  simpa only [card_pair hne,Nat.cast_ofNat] using
    count_le P {i,k} (by simp only [mem_insert,mem_singleton]; grind)

/-- The two coordinates are distinct even at ties. -/
theorem top_two (hd : 3 ≤ d) (hx : x ∈ simplex (Fin d)) :
    ∃ i k, i ≠ k ∧ 1 ≤ x i * d ∧ 1 ≤ x i + ((d:ℝ)-1)*x k := by
  have hp : 0 < d := by omega
  have : NeZero d := ⟨hp.ne'⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
  have card : ((univ : Finset (Fin d)).erase i).card = d-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  obtain ⟨k,hk,hm⟩ := exists_max_image (univ.erase i) x (card_pos.mp (by rw [card]; omega))
  refine ⟨i,k,(mem_erase.mp hk).1.symm,?_,?_⟩
  · have e := sum_le_card_nsmul univ x (x i) hi
    rw [card_univ,Fintype.card_fin,nsmul_eq_mul,hx.2,mul_comm] at e
    exact e
  · have e := sum_le_card_nsmul (univ.erase i) x (x k) hm
    rw [card,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one] at e
    have v := add_le_add_right e (x i)
    rwa [add_sum_erase _ x (mem_univ i),hx.2] at v

theorem far_edge (hd : 3 ≤ d) {i k : Fin d} {t : ℝ}
    (h₂ : 1 ≤ x i + ((d:ℝ)-1)*x k) (hf : ((d:ℝ)-1)^2*x k < t) :
    1-t/((d:ℝ)-1) < x i := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-1 := by linarith
  suffices 1-x i < t/((d:ℝ)-1) by linarith
  rw [lt_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right h₂ hp.le]

theorem reversed_const (ha : 2 ≤ a) {c : Fin M → ℝ} {b : ℝ} (hc : ∀ j, b ≤ c j) :
    b*Z a M ≤ ∑ j, W a j.rev * c j := by
  rw [mul_comm, Z,← reverse_sum (W a : Fin M → ℝ),sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (W_pos ha _).le

theorem one_bad_scale (ha : 2 ≤ a) (hs : Separated d h)
    {c : Fin M → ℝ} {b : ℝ} (lo : ∀ j, h j < b → 2 ≤ c j) (mid : ∀ j, 1 ≤ c j)
    (hi : ∀ j, ((d:ℝ)-1)^2*b < h j → a ≤ c j) :
    2*Z a M - 1 ≤ ∑ j, W a j.rev * c j := by
  let A := univ.filter fun j => b ≤ h j
  by_cases hA : A.Nonempty
  · obtain ⟨j,hj,hm⟩ := exists_min_image A id hA
    refine backward_bound ha j c ?_ (mid j) ?_
    · intro i hij
      apply lo
      exact lt_of_not_ge fun he => hij.not_ge (hm i (mem_filter.mpr ⟨mem_univ _,he⟩))
    · intro i hij
      exact hi i ((mul_le_mul_of_nonneg_left (mem_filter.mp hj).2
        (sq_nonneg _)).trans_lt (hs.gap j i hij))
  · refine (sub_le_self _ zero_le_one).trans (reversed_const ha fun j => lo j ?_)
    exact lt_of_not_ge fun he => hA ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩

variable [NeZero d]

theorem start_hit (ha : 2 ≤ a) (i : Fin d) {t : ℝ} (hi : t < x i) :
    Hit (block a i) (hard t i) x :=
  ⟨i,start_mem ha i,by simpa [hard] using hi⟩

theorem all_starts (sz : Size d w a) (hs : Scales h) (j : Fin M) (i : Fin d)
    (hi : 1-h j/((d:ℝ)-1) < x i) : a ≤ losses a (h j) x := by
  let A := univ.filter fun c => i ∈ block a c
  have e : A.card = a := starts_card (sz.bounds.1.trans sz.bounds.2.1) i
  unfold losses
  refine (show (a:ℝ) = (A.card:ℝ) by rw [e]).le.trans (count_le _ A ?_)
  exact fun c hc => ⟨i,(mem_filter.mp hc).2,
    (hard_bounds sz.dim (hs.pos j) (hs.half j) c i).2.trans_lt hi⟩

/-- Sharp weighted loss on **each** simplex point, including vertices,
ties and the case of no positive scales. -/
theorem fee_lower (sz : Size d w a) (hs : Separated d h) (hx : x ∈ simplex (Fin d)) :
    T a M ≤ fee a h x := by
  obtain ⟨i,k,hne,hi,h₂⟩ := top_two sz.dim hx
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast sz.dim
  have hd : (0:ℝ) < d := by linarith
  have hi' : 0 < x i := (mul_lt_mul_iff_of_pos_right hd).mp (by rw [zero_mul]; linarith)
  have ht (j : Fin M) : h j < x i :=
    (mul_lt_mul_iff_of_pos_right hd).mp ((hs.tiny j).trans_le hi)
  have heavy (j : Fin M) (he : ((d:ℝ)-1)^2 * x k < h j) : a ≤ losses a (h j) x :=
    all_starts sz hs.toScales j i (far_edge sz.dim h₂ he)
  unfold fee
  by_cases hk : 0 < x k
  · have low (j : Fin M) (he : h j < x k) : 2 ≤ losses a (h j) x := by
      exact at_least_two i k hne (start_hit sz.lower i (ht j)) (start_hit sz.lower k he)
    have mid (j : Fin M) : 1 ≤ losses a (h j) x :=
      at_least_one i (start_hit sz.lower i (ht j))
    have p := one_bad_scale sz.lower hs low mid heavy
    have q := at_least_two (P:=fun l => 0 < x l) i k hne hi' hk
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left q (H_pos sz.lower).le) p)
    unfold T H
    exact le_of_eq (by ring)
  · have low (j : Fin M) : a ≤ losses a (h j) x :=
      heavy j ((mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt hk)).trans_lt (hs.pos j))
    have q := at_least_one (P:=fun l => 0 < x l) i hi'
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left q (H_pos sz.lower).le)
      (reversed_const sz.lower low))
    rw [mul_one,add_comm,T]

end BlueSkies.CoverageScales
