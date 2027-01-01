module
public import BlueSkies.CoverageNextPrices

/-! Put the prices on observed cells. The exact ordered-mark witness and
the cell-wise allocation programme turn them into an upper bound on
attainable coverage for a positive-length table. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {d q r m : ℕ} [NeZero d]

namespace Pricing
variable {J : Type} [Fintype J] (S : Pricing d J)

open Pattern

def mask : Mask (Fin d ⊕ J) d :=
  Sum.elim (fun i => {i,i+1}) (fun j => {S.c j,S.c j+1} ∪ {S.a j,S.a j+1})

theorem width (x : (Fin d ⊕ J)) : (S.mask x).card ≤ 3 := by
  have pair (i k : Fin d) (e : i+1=k) :
      ( {i,i+1} ∪ {k,k+1} : Finset (Fin d)).card ≤ 3 := by
    subst k
    have sub : ({i,i+1} ∪ {i+1,i+1+1} : Finset (Fin d)) ⊆ {i,i+1,i+1+1} := by
      intro x hx
      simp only [mem_union,mem_insert,mem_singleton] at *
      tauto
    exact (card_le_card sub).trans (by
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_two) 1))
  rcases x with i|j
  · exact (card_le_two).trans (by omega)
  simp only [mask,Sum.elim_inr]
  rcases S.adjacent j with h|h
  · exact pair _ _ h
  rw [union_comm]; exact pair _ _ h

theorem cells (z : (Pattern.Play (Fin d ⊕ J) d)) (x : (Fin d ⊕ J)) (hf : S.forced z x) :
    ∃ i, Both S.mask x i ∧ S.word.charges z x i := by
  rcases x with i|j
  · exact ⟨i,by simp [Both,mask],hf⟩
  rcases hf with h|h
  · exact ⟨S.c j,by simp [Both,mask],h⟩
  exact ⟨S.a j,by simp [Both,mask],h⟩

theorem total_price (hd : 4 ≤ d) :
    (∑ x, S.price x * (S.mask x).card) ≤ 2*(d:ℝ)-∑ j, S.w j := by
  rw [←S.sum_price,Fintype.sum_sum_type,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i _
    simp only [mask,price,Sum.elim_inl,card_pair (succ_ne (by omega : 3 ≤ d) i).symm]
    push_cast; exact le_of_eq (mul_comm _ _)
  apply sum_le_sum
  intro j _
  rw [mul_comm 3]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast S.width (.inr j)) (S.w_pos j).le

theorem charge (hd : 4 ≤ d) (z : Move S.word) {u : ℝ} (hu : 0 ≤ u)
    (v : (Fin d ⊕ J) → Fin d → ℝ) (nn : ∀ x i, 0 ≤ v x i)
    (covers : ∀ x i, Both S.mask x i → S.word.charges z.val x i → u ≤ v x i + v x (i+1)) :
    u ≤ ∑ x, S.price x * ∑ i ∈ S.mask x, v x i := by
  refine (le_mul_of_one_le_left hu (S.priced hd z.property)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.price_pos _).le
  by_cases hit : S.forced z.val x
  case neg => rw [no hit,zero_mul]; exact sum_nonneg fun _ _ => nn _ _
  rw [yes hit,one_mul]
  obtain ⟨i,hi,hc⟩ := S.cells _ _ hit
  refine (covers x i hi hc).trans ?_
  have sub : ({i,i+1} : Finset (Fin d)) ⊆ S.mask x := by
    intro k hk
    rcases mem_insert.mp hk with rfl|h
    · exact hi.1
    simpa [mem_singleton.mp h] using hi.2
  have le := sum_le_sum_of_subset_of_nonneg sub (f:=v x) (fun i _ _ => nn _ _)
  simpa only [sum_pair (succ_ne (by omega : 3 ≤ d) i).symm] using le

theorem lower (hd : 4 ≤ d) (positive : 0 < 2*(d:ℝ)-∑ j, S.w j) {L : ℝ} (nn : 0 ≤ L)
    (lp : LP S.word S.mask (fun _ _ => L)) : 1/(2*(d:ℝ)-∑ j, S.w j) ≤ L := by
  obtain ⟨p,v,hp,hc,hb⟩ := lp
  have le := sum_le_sum (s:=univ) (fun z _ =>
    S.charge hd z (p.ok.1 z) (v z) (fun x i => (hp z x i).1) (hc z))
  rw [p.ok.2,sum_comm] at le
  rw [div_le_iff₀ positive,mul_comm]
  refine le.trans ((show _ ≤ (∑ x, S.price x * (S.mask x).card)*L from ?_).trans
    (mul_le_mul_of_nonneg_right (S.total_price hd) nn))
  rw [sum_mul]
  apply sum_le_sum
  intro x _
  rw [←mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (S.price_pos _).le
  rw [sum_comm]
  simpa using sum_le_sum (s:=S.mask x) (g:=fun _ => L)
    (fun i _ => hb x i)

theorem witness (hd : 4 ≤ d) (positive : 0 < 2*(d:ℝ)-∑ j, S.w j) :
    ∃ B : Table (Fin d ⊕ J) d, B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum ≤ 1-1/(2*(d:ℝ)-∑ j, S.w j) := by
  obtain ⟨B,hE,hc,hp,he⟩ := witnessed (by omega : 3 ≤ d) S.mask (Equiv.refl _) S.word
  refine ⟨B,hc,fun i => by rw [hE]; exact S.width _,hp,?_⟩
  have hq : B.optimum ≤ 1 := by rw [B.unrestricted.1]; exact B.unrestricted.2.1.1
  have lp := (he (fun _ _ => 1-B.optimum) (fun _ _ => sub_nonneg.mpr hq)).mp
    ((criterion hq).mp le_rfl)
  have hmask : rotate S.mask (Equiv.refl _) = S.mask := by ext; simp [rotate]
  rw [hmask] at lp
  have le := S.lower hd positive (sub_nonneg.mpr hq) lp
  linarith

end Pricing

theorem Schedule.witness (S : Schedule d q r) (hd : 4 ≤ d) (hr : r < d) :
    ∃ B : Table S.Row d, B.Local ∧ (∀ i, (B.E i).card ≤ 3) ∧
      (∀ x i, B.l x i < B.u x i) ∧ B.optimum ≤ floorQ d q r := by
  have eq : 2*(d:ℝ)-∑ j, S.pricing.w j = 2*(d:ℝ)-F d q r :=
    S.pricing.sum_price.symm.trans (S.sum_price hr)
  unfold floorQ
  rw [←eq]
  exact S.pricing.witness hd (eq.symm ▸ F_pos_den hr)

end BlueSkies.CoverageScales.Triples
