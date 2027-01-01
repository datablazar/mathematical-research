module
public import BlueSkies.CoverageNextGuarantee

/-! Construct all parity-allowed schedules. Pair consecutive positions,
using a directed cycle for odd dimensions of uniform positive degree. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {d q r m : ℕ} [NeZero d]

def level (q r : ℕ) (i : Fin d) := q + if i.val < r then 1 else 0

structure Schedule (d q r : ℕ) [NeZero d] where
  P : Equiv.Perm (Fin d)
  out : Fin d → ℕ
  adj : ∀ i, 0 < out i → i+1=P i ∨ P i+1=i
  eq : ∀ i, level q r (P i) = level q r i
  balance : ∀ i, out i + out (P.symm i) = level q r i
  half : ∀ i, 2*out i ≤ level q r i+1

omit [NeZero d] in
theorem level_sum (q : ℕ) (hr : r < d) :
    ∑ i : Fin d, level q r i = d*q+r := by
  have mask : univ.filter (fun i : Fin d => i.val < r) = Iio (⟨r,hr⟩ : Fin d) := by
    ext i
    simp [Fin.lt_def]
  simp only [level,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ←card_filter,mask,Fin.card_Iio]

omit [NeZero d] in
theorem level_f (q : ℕ) (hr : r < d) :
    ∑ i : Fin d, f (level q r i) = 2*F d q r := by
  have mask : univ.filter (fun i : Fin d => i.val < r) = Iio (⟨r,hr⟩ : Fin d) := by
    ext i
    simp [Fin.lt_def]
  have e (i : Fin d) : f (level q r i) =
      f q + (if i.val<r then (1:ℝ) else 0)*(f (q+1)-f q) := by
    unfold level; split <;> simp
  simp only [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←sum_mul,sum_boole,mask,Fin.card_Iio,F]
  ring

private def mate (i : Fin d) : Fin d :=
  if h : i.val+1 < d ∧ i.val % 2 = 0 then ⟨i.val+1,h.1⟩
  else if i.val % 2 = 1 then ⟨i.val-1,by omega⟩ else i

omit [NeZero d] in
private theorem mate_val (i : Fin d) :
    (mate i).val = if i.val + 1 < d ∧ i.val % 2 = 0 then i.val+1
      else if i.val % 2 = 1 then i.val-1 else i.val := by
  unfold mate
  split_ifs <;> rfl

omit [NeZero d] in
private theorem mate_inv : Function.Involutive (mate : Fin d → Fin d) := by
  intro i
  apply Fin.ext
  simp only [mate_val]
  split_ifs <;> omega

theorem schedule_exists (hr : r < d) (size : 2*m = d*q+r)
    (allowed : Even d ∨ q=0 ∨ r=0) : Nonempty (Schedule d q r) := by
  by_cases full : Even d ∨ q=0
  case neg =>
    have rz : r=0 := by tauto
    have odd : d%2=1 := by rw [Nat.even_iff] at full; omega
    have even : q%2=0 := by
      have e : (d*q)%2=0 := by omega
      rw [Nat.mul_mod,odd,one_mul,Nat.mod_mod] at e
      exact e
    subst r
    refine ⟨⟨Equiv.addRight 1,fun _ => q/2,fun _ _ => .inl rfl,?_,?_,?_⟩⟩
    · intro i; simp [level]
    · intro i; simp [level]; omega
    · intro i; simp [level]; omega
  rw [Nat.even_iff] at full
  have re : r%2=0 := by
    rcases full with he|e
    · have e : (d*q)%2=0 := by rw [Nat.mul_mod,he,zero_mul]; norm_num
      omega
    subst q; simp at size; omega
  let p : Equiv.Perm (Fin d) := Function.Involutive.toPerm _ mate_inv
  have same (i : Fin d) : level q r (p i) = level q r i := by
    change level q r (mate i) = level q r i
    simp only [level,mate_val]
    split_ifs <;> omega
  let out (i : Fin d) := if i.val % 2 = 0 then (level q r i+1)/2 else level q r i/2
  refine ⟨⟨p,out,?_,same,?_,?_⟩⟩
  · intro i ho
    have hv := mate_val i
    change i+1 = mate i ∨ mate i+1=i
    by_cases hi : i.val % 2 = 1
    · right
      have he : (mate i).val = i.val - 1 := by split_ifs at hv <;> omega
      apply Fin.ext
      rw [Fin.val_add_one_of_lt' (by omega : (mate i).val+1 < d)]
      omega
    left
    have lt : i.val+1 < d := by
      simp only [out,level] at ho
      split_ifs at ho <;> omega
    exact Fin.ext (by rw [Fin.val_add_one_of_lt' lt]; split_ifs at hv <;> omega)
  · intro i
    change out i + out (p i) = _
    simp only [out,same]
    have hv : (p i).val = _ := mate_val i
    simp only [level]
    split_ifs at hv ⊢ <;> omega
  intro i
  unfold out
  split <;> omega

end BlueSkies.CoverageScales.Triples
