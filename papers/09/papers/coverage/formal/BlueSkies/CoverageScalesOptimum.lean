module
public import BlueSkies.CoverageScalesSharp

/-! The value of the normalised finite-law game is attained. Only d
anchor constraints and d constraints per scale are needed for sharpness. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} {h : Fin M → ℝ} {X : Type} [Fintype X]
    {μ : Law X} {f : X → Fin d → ℝ} {L : ℝ}

theorem mean_const (μ : Law X) (b : ℝ) : (∑ x, μ.p x * b) = b := by
  rw [← sum_mul,μ.ok.2,one_mul]

theorem mean_count {P : X → Fin d → Prop} {b : ℝ}
    (he : ∀ i, prob μ (fun x => P x i) ≤ b) :
    (∑ x, μ.p x * ∑ i, bit (P x i)) ≤ d*b := by
  simp only [mul_sum]
  rw [sum_comm]
  simpa only [prob,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ (fun i => prob μ (fun x => P x i)) b (fun i _ => he i)

theorem fee_upper (sz : Size d w a)
    (anchors : ∀ i, prob μ (fun x => 0 < f x i) ≤ L*2)
    (rows : ∀ j c, prob μ (fun x => Hit (block a c) (hard (h j) c) (f x)) ≤ L*w) :
    (∑ x, μ.p x * fee a h (f x)) ≤ L*D d w a M := by
  have q := mean_count (P:=fun x i => 0 < f x i) anchors
  have v (j : Fin M) : (∑ x, μ.p x * losses a (h j) (f x)) ≤ d*(L*w) :=
    mean_count (P:=fun x c => Hit (block a c) (hard (h j) c) (f x)) (rows j)
  have b : (∑ x, μ.p x * (∑ j, W a j.rev * losses a (h j) (f x))) ≤ Z a M * (d*(L*w)) := by
    change value (fun x j => losses a (h j) (f x)) μ.p (fun j => W a j.rev) ≤ _
    rw [swap (fun x j => losses a (h j) (f x)) μ.p (fun j => W a j.rev),
      Z,← reverse_sum (W a : Fin M → ℝ),sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (v j) (W_pos sz.lower _).le
  simp only [fee,mul_add,sum_add_distrib]
  rw [show (∑ x, μ.p x * (H a M * ∑ i, bit (0 < f x i))) =
          H a M * (∑ x, μ.p x * ∑ i, bit (0 < f x i)) by
        rw [mul_sum (a:=H a M)]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left q (H_pos sz.lower).le) b)
  unfold D
  exact le_of_eq (by ring)

variable [NeZero d]

/-- Necessity from the full-row test on the anchors and the extremal
blocks only. Arbitrary finite probability spaces are allowed. -/
theorem lower (sz : Size d w a) (hs : Separated d h)
    (hf : ∀ x, f x ∈ simplex (Fin d))
    (anchors : ∀ i, prob μ (fun x => 0 < f x i) ≤ L*2)
    (rows : ∀ j c, prob μ (fun x => Hit (block a c) (hard (h j) c) (f x)) ≤ L*w) :
    rate d w a M ≤ L := by
  apply (div_le_iff₀ (D_pos sz M)).mpr
  refine le_trans ?_ (fee_upper sz anchors rows)
  exact (mean_const μ (T a M)).symm.le.trans
    (Laws.compare μ fun x => fee_lower sz hs (hf x))

def Universal (d w : ℕ) [NeZero d] (h : Fin M → ℝ) (L : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (μ : Law X) (f : X → Fin d → ℝ),
    (∀ x, f x ∈ simplex (Fin d)) ∧ ∀ J s, Row w h J s → Hall μ f J s L

theorem attainable (sz : Size d w a) (hs : Scales h) :
    Universal d w h (rate d w a M) :=
  ⟨Draw d M,inferInstance,mixture sz M,draw h,draw_mem hs,fun _ _ r => all_tests sz hs r⟩

theorem boundary_singleton (hd : 3 ≤ d) (i : Fin d) :
    (boundary {i}).card = 2 := by
  simp [boundary,(succ_ne hd i).symm]

theorem optimum (sz : Size d w a) (hs : Separated d h) :
    IsLeast {L | Universal d w h L} (rate d w a M) := by
  refine ⟨attainable sz hs.toScales,?_⟩
  rintro L ⟨X,inst,μ,f,hf,hp⟩
  apply lower (μ:=μ) sz hs hf
  · intro i
    have e := hp _ _ (anchor_row sz h i) {i} Subset.rfl
    simpa [Hit,boundary_singleton sz.dim] using e
  · intro j c
    have e := hp _ _ (hard_row sz hs.toScales j c) (block a c) Subset.rfl
    rwa [boundary_block sz c] at e

theorem sharp (sz : Size d w a) (M : ℕ) :
    ∃ h : Fin M → ℝ, Separated d h ∧ IsLeast {L | Universal d w h L} (rate d w a M) := by
  obtain ⟨h,hs⟩ := separated_exists sz.dim M
  exact ⟨h,hs,optimum sz hs⟩

end BlueSkies.CoverageScales
