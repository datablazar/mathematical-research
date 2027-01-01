module
public import BlueSkies.CoverageNextSchedule

/-! Turn a schedule into an ordered list of triples, with prices for each
row and a precise count of initial and final segments of parallel edges. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {d q r m : ℕ} [NeZero d]

namespace Schedule
variable (S : Schedule d q r)

abbrev Job := Σ i, Fin (S.out i)

abbrev Row := Fin d ⊕ S.Job

def c (j : S.Job) := j.fst

def a (j : S.Job) := S.P (S.c j)

def b (_S : Schedule d q r) (i : Fin d) := unitPrice (level q r i)

def w (j : S.Job) := S.b (S.c j)

def key (j : S.Job) := (j.snd.val+1:ℝ)*S.w j

def keyRow : S.Row → ℝ := Sum.elim (fun _ => 0) S.key

def word : Pattern.Word S.Row d :=
  ⟨(Pattern.ranks S.keyRow).choose, Sum.elim id S.c⟩

def before (t j : S.Job) := S.word.rank (.inr t) < S.word.rank (.inr j)

def price : S.Row → ℝ := Sum.elim (S.b) S.w

theorem ordered (x y : S.Row) (le : S.word.rank x ≤ S.word.rank y) :
    S.keyRow x ≤ S.keyRow y := (Pattern.ranks S.keyRow).choose_spec x y le

theorem adjacent (j : S.Job) : S.c j+1 = S.a j ∨ S.a j+1 = S.c j :=
  S.adj j.fst (Nat.zero_lt_of_lt j.snd.isLt)

theorem jobs (hr : r < d) (size : 2*m=d*q+r) : Fintype.card S.Job = m := by
  have equal : (∑ i, S.out i) + (∑ i, S.out i) = d*q+r := by
    conv_lhs => rhs; rw [←Equiv.sum_comp S.P.symm S.out]
    rw [←sum_add_distrib]
    simp only [S.balance]
    exact level_sum q hr
  simp only [Job,Fintype.card_sigma,Fintype.card_fin]
  omega

theorem b_pos (i : Fin d) : 0 < S.b i := by unfold b unitPrice; positivity

theorem w_pos (j : S.Job) : 0 < S.w j := S.b_pos _

theorem price_pos (x : S.Row) : 0 < S.price x := by
  rcases x with i|j
  · exact S.b_pos _
  exact S.w_pos _

theorem key_pos (j : S.Job) : 0 < S.key j := mul_pos (by positivity) (S.w_pos _)

theorem initial (i : Fin d) (j : S.Job) : S.word.rank (.inl i) < S.word.rank (.inr j) :=
  lt_of_not_ge fun e => (S.key_pos j).not_ge (S.ordered _ _ e)

theorem b_same (i : Fin d) : S.b (S.P.symm i) = S.b i := by
  unfold b
  rw [←S.eq (S.P.symm i),S.P.apply_symm_apply]

theorem price_balance (i : Fin d) :
    S.b i + (S.out i:ℝ) * S.b i + (S.out (S.P.symm i):ℝ) * S.b i = 1 := by
  have h : (S.out i:ℝ) + S.out (S.P.symm i) = level q r i := by exact_mod_cast S.balance i
  rw [add_assoc,←add_mul,h]
  unfold b unitPrice
  field_simp
  ring

theorem out_half (i : Fin d) : 1/2 ≤ S.b i + (S.out i:ℝ) * S.b i := by
  have le : 2 * (S.out (S.P.symm i):ℝ) ≤ level q r i + 1 := by
    have e := S.eq (S.P.symm i)
    rw [S.P.apply_symm_apply] at e
    exact_mod_cast (S.half _).trans_eq (congrArg (·+1) e.symm)
  have in_le : (S.out (S.P.symm i):ℝ) * S.b i ≤ 1/2 := by
    unfold b unitPrice
    field_simp
    linarith
  linarith [S.price_balance i]

theorem out_sum (i : Fin d) (p : S.Job → Prop) :
    (∑ j, S.w j * bit (S.c j=i ∧ p j)) =
      (#{l : Fin (S.out i) | p ⟨i,l⟩}:ℝ)*S.b i := by
  rw [Fintype.sum_sigma,sum_eq_single i]
  · simp only [w,c,bit,eq_self,true_and,←mul_sum,sum_boole]
    exact mul_comm _ _
  · intro k _ ne
    simp [c,ne]
  simp

theorem in_sum (i : Fin d) (p : S.Job → Prop) :
    (∑ j, S.w j * bit (S.a j=i ∧ p j)) =
      (#{l : Fin (S.out (S.P.symm i)) | p ⟨S.P.symm i,l⟩}:ℝ)*S.b i := by
  simp only [a,←Equiv.eq_symm_apply]
  rw [S.out_sum,S.b_same]

theorem pay_out (i : Fin d) :
    (∑ j, S.w j * bit (S.c j=i)) = (S.out i:ℝ) * S.b i := by
  simpa using S.out_sum i (fun _ => True)

theorem pay_in (i : Fin d) :
    (∑ j, S.w j * bit (S.a j=i)) = (S.out (S.P.symm i):ℝ) * S.b i := by
  simpa using S.in_sum i (fun _ => True)

theorem sum_price (hr : r < d) :
    2*(∑ i, S.b i) + 3*(∑ j, S.w j) = 2*(d:ℝ)-F d q r := by
  have complement (i : Fin d) : S.b i + f (level q r i) = 1 := by
    unfold b unitPrice f
    field_simp
    ring
  have h : (∑ i, S.b i) + 2*F d q r = d := by
    rw [←level_f q hr,←sum_add_distrib]
    simp [complement]
  have out : (∑ i, (S.out i:ℝ) * S.b i) = ∑ j, S.w j := by
    simp only [Job,Fintype.sum_sigma,w,c,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have inc : (∑ i, (S.out (S.P.symm i):ℝ) * S.b i) = ∑ j, S.w j := by
    rw [←out,←Equiv.sum_comp S.P.symm (fun i => (S.out i:ℝ) * S.b i)]
    simp only [S.b_same]
  have all := sum_congr (s₁:=univ) rfl (fun i _ => S.price_balance i)
  simp only [sum_add_distrib,out,inc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at all
  linarith only [h,all]

theorem earlier (j : S.Job) :
    S.key j ≤ S.b (S.c j) + ∑ t, S.w t * bit (S.c t=S.c j ∧ S.before t j) := by
  rw [S.out_sum (S.c j) (fun t => S.before t j)]
  have le : Iio j.snd ⊆ univ.filter (fun l => S.before ⟨j.fst,l⟩ j) := by
    intro l hl
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_not_ge fun e => ?_⟩
    have k : S.key j ≤ S.key ⟨j.fst,l⟩ := S.ordered _ _ e
    have lt : (l.val:ℝ) < j.snd.val := by exact_mod_cast (mem_Iio.mp hl : l < j.snd)
    exact (mul_lt_mul_of_pos_right (add_lt_add_left lt 1) (S.w_pos j)).not_ge k
  have count := card_le_card le
  rw [Fin.card_Iio] at count
  have price := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr count)
    (S.b_pos (S.c j)).le
  unfold key w c
  unfold c at price
  linarith only [price]

theorem incoming (j : S.Job) (k : Fin d) :
    ∑ t, S.w t * bit (S.a t=k ∧ ¬ S.before j t) ≤ S.key j := by
  rw [S.in_sum k (fun t => ¬ S.before j t)]
  let i := S.P.symm k
  let A := univ.filter (fun l : Fin (S.out i) => ¬ S.before j ⟨i,l⟩)
  convert (show (A.card:ℝ)*S.b k ≤ S.key j from ?_) using 1
  · dsimp [A,i]
    congr 4
  by_cases hn : A.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]; exact (S.key_pos j).le
  obtain ⟨l,hl,hmax⟩ := exists_max_image A id hn
  have le : A.card ≤ l.val+1 := by
    have sub : A ⊆ Iic l := fun b hb => mem_Iic.mpr (hmax b hb)
    simpa using card_le_card sub
  have key : S.key ⟨i,l⟩ ≤ S.key j := S.ordered _ _ (le_of_not_gt (mem_filter.mp hl).2)
  refine le_trans ?_ key
  change _ ≤ (l.val+1:ℝ)*S.b (S.P.symm k)
  rw [S.b_same]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (S.b_pos _).le

theorem later (j : S.Job) (k : Fin d) :
    1 - S.key j ≤ S.b k + (∑ t, S.w t * bit (S.c t=k))
      + ∑ t, S.w t * bit (S.a t=k ∧ S.before j t) := by
  have sum : (∑ t, S.w t * bit (S.a t=k ∧ S.before j t)) +
      (∑ t, S.w t * bit (S.a t=k ∧ ¬ S.before j t)) = ∑ t, S.w t * bit (S.a t=k) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases e : S.before j t <;> simp [e]
  rw [S.pay_out]
  rw [S.pay_in] at sum
  linarith [S.incoming j k,S.price_balance k]

end Schedule

end BlueSkies.CoverageScales.Triples
