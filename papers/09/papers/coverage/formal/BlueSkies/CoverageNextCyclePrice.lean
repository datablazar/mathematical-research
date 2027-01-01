module
public import BlueSkies.CoverageNextSlide

/-! A price certificate with T_i divided equally among each bundle.
The anchor at i has the same price as an outgoing edge. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} [NeZero d] {J : Type} [Fintype J]

namespace Orbit
variable (S : Orbit d p k s)

def out (_S : Orbit d p k s) := size (d:=d) p k s

abbrev Job := Σ i, Fin (S.out i)

abbrev Row := Fin d ⊕ S.Job

def c (j : S.Job) := j.fst

def a (j : S.Job) := S.c j + 1

def anchor (i : Fin d) := 1-S.T i-S.T (i-1)

def w (j : S.Job) := S.anchor (S.c j)

def key (j : S.Job) := (j.snd.val+1:ℝ)*S.w j

def before := precedes S.c S.key

theorem ordered (j t : S.Job) (le : ¬ S.before t j) :
    S.key j ≤ S.key t :=
  (Pattern.ranks (Sum.elim (fun _ : Fin d => 0) S.key)).choose_spec
    (.inr j) (.inr t) (le_of_not_gt le)

theorem jobs : Fintype.card S.Job = rows d p k s := by
  simp only [Job,Fintype.card_sigma,Fintype.card_fin]
  exact size_sum S.band

theorem paid (i : Fin d) : (S.out i:ℝ)*S.anchor i = S.T i := (S.equation i).symm

theorem anchor_pos (i : Fin d) : 0 < S.anchor i := by
  have hp : 0 < min (p:ℝ) k := zero_lt_one.trans_le (min_bound S.band)
  have e : 0 < S.T i := lt_of_lt_of_le (by positivity) (S.lower i)
  rw [←S.paid] at e
  exact pos_of_mul_pos_right e (by positivity)

theorem w_pos (j : S.Job) : 0 < S.w j := S.anchor_pos _

theorem key_pos (j : S.Job) : 0 < S.key j := mul_pos (by positivity) (S.w_pos _)

theorem out_sum (i : Fin d) (p : S.Job → Prop) :
    (∑ j, S.w j * bit (S.c j=i ∧ p j)) =
      (#{l : Fin (S.out i) | p ⟨i,l⟩}:ℝ)*S.anchor i := by
  rw [Fintype.sum_sigma,sum_eq_single i]
  · simp only [w,c,bit,eq_self,true_and,←mul_sum,sum_boole]
    exact mul_comm _ _
  · intro k _ ne
    simp [c,ne]
  simp


theorem in_sum (i : Fin d) (P : S.Job → Prop) :
    (∑ j, S.w j * bit (S.a j=i ∧ P j)) =
      (#{l : Fin (S.out (i-1)) | P ⟨i-1,l⟩}:ℝ)*S.anchor (i-1) := by
  simp only [a,←eq_sub_iff_add_eq]
  exact S.out_sum _ P

theorem pay_out (i : Fin d) : amount S.c S.w i = S.T i := by
  rw [←S.paid]
  simpa [amount] using S.out_sum i (fun _ => True)

theorem pay_in (i : Fin d) : amount S.a S.w i = S.T (i-1) := by
  rw [←S.paid]
  simpa [amount] using S.in_sum i (fun _ => True)

theorem balance (i : Fin d) : S.anchor i + amount S.c S.w i + amount S.a S.w i = 1 := by
  rw [S.pay_out,S.pay_in,anchor]
  ring

theorem earlier (j : S.Job) :
    S.key j ≤ S.anchor (S.c j) + ∑ t, S.w t * bit (S.c t=S.c j ∧ S.before t j) := by
  rw [S.out_sum (S.c j) (fun t => S.before t j)]
  have le : Iio j.snd ⊆ univ.filter (fun l => S.before ⟨j.fst,l⟩ j) := by
    intro l hl
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_not_ge fun e => ?_⟩
    have k : S.key j ≤ S.key ⟨j.fst,l⟩ := S.ordered _ _ (not_lt.mpr e)
    have lt : (l.val:ℝ) < j.snd.val := by exact_mod_cast (mem_Iio.mp hl : l < j.snd)
    exact (mul_lt_mul_of_pos_right (add_lt_add_left lt 1) (S.w_pos j)).not_ge k
  have count := card_le_card le
  rw [Fin.card_Iio] at count
  have price := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr count)
    (S.anchor_pos (S.c j)).le
  unfold key w c
  unfold c at price
  linarith only [price]

theorem incoming (j : S.Job) (k : Fin d) :
    ∑ t, S.w t * bit (S.a t=k ∧ ¬ S.before j t) ≤ S.key j := by
  rw [S.in_sum k (fun t => ¬ S.before j t)]
  let i := k-1
  let A := univ.filter (fun l : Fin (S.out i) => ¬ S.before j ⟨i,l⟩)
  convert (show (A.card:ℝ)*S.anchor i ≤ S.key j from ?_) using 1
  · dsimp [A,i]
    congr 4
  by_cases hn : A.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]; exact (S.key_pos j).le
  obtain ⟨l,hl,hmax⟩ := exists_max_image A id hn
  have le : A.card ≤ l.val+1 := by
    have sub : A ⊆ Iic l := fun b hb => mem_Iic.mpr (hmax b hb)
    simpa using card_le_card sub
  have key : S.key ⟨i,l⟩ ≤ S.key j := S.ordered _ _ (mem_filter.mp hl).2
  refine le_trans ?_ key
  change _ ≤ (l.val+1:ℝ)*S.anchor (k-1)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (S.anchor_pos _).le


theorem later (j : S.Job) (i : Fin d) :
    1-S.key j ≤ S.anchor i + amount S.c S.w i +
      ∑ t, S.w t * bit (S.a t=i ∧ S.before j t) := by
  have sum : (∑ t, S.w t * bit (S.a t=i ∧ S.before j t)) +
      (∑ t, S.w t * bit (S.a t=i ∧ ¬ S.before j t)) = amount S.a S.w i := by
    rw [amount,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    by_cases e : S.before j t <;> simp [e]
  linarith only [sum,S.incoming j i,S.balance i]

def pricing : Pricing d S.Job where
  c := S.c
  a := S.a
  b := S.anchor
  w := S.w
  key := S.key
  adjacent := fun _ => Or.inl rfl
  b_pos := S.anchor_pos
  w_pos := S.w_pos
  key_pos := S.key_pos
  balance := S.balance
  out_half := fun i => by rw [S.pay_out,anchor];linarith [S.upper (i-1)]
  earlier := S.earlier
  later := S.later

theorem price : ∑ j, S.pricing.w j = ∑ i, S.T i := by
  change (∑ j, S.w j) = _
  simp only [Job,Fintype.sum_sigma,w,c,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,S.paid]

end Orbit

end BlueSkies.CoverageScales.Triples.OddCycle
