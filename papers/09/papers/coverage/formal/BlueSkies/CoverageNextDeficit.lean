module
public import BlueSkies.CoverageNextEnergy

/-! The deficit identity and its two equality tests, before using adjacency
in the cycle. Degrees include parallel edges. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {J : Type} [Fintype J]
variable {d : ℕ} (c a : J → Fin d)

def count (c : J → Fin d) (i : Fin d) := #{j | c j=i}

def deg (c a : J → Fin d) (i : Fin d) := count c i + count a i

def unitPrice (t : ℕ) := 1/((t:ℝ)+1)

def f (t : ℕ) : ℝ := t/((t:ℝ)+1)

def F (d q r : ℕ) := (((d:ℝ)-r)*f q + r*f (q+1))/2

def err (c : J → Fin d) (v : J → ℝ) (i : Fin d) (b : ℝ) :=
  ∑ j, if c j=i then (v j-b)^2 else 0

def deficit (v : J → ℝ) (i : Fin d) :=
  (D c a v i-f (deg c a i))^2 +
    err c v i (unitPrice (deg c a i)) + err a v i (unitPrice (deg c a i))

theorem count_sum : ∑ i, count c i = Fintype.card J := by
  simpa [count] using sum_fiberwise univ c (fun _ => (1:ℕ))

theorem deg_sum : ∑ i, deg c a i = 2*Fintype.card J := by
  simp only [deg,sum_add_distrib,count_sum,two_mul]

theorem err_nn (v : J → ℝ) (i : Fin d) (b : ℝ) : 0 ≤ err c v i b :=
  sum_nonneg fun _ _ => by split; exact sq_nonneg _; exact le_rfl

theorem err_value (v : J → ℝ) (i : Fin d) (b : ℝ) :
    err c v i b = ss (sel c v i) - 2*b*wt c v i + (count c i:ℝ)*b^2 := by
  unfold count ss wt
  rw [←sum_boole,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold sel
  split <;> ring

theorem err_eq {v : J → ℝ} {i : Fin d} {b : ℝ}
    (h : err c v i b = 0) {j : J} (he : c j = i) : v j = b := by
  have hle : (v j-b)^2 ≤ err c v i b := by
    unfold err
    simpa only [he,↓reduceIte] using single_le_sum
      (f:=fun k => if c k=i then (v k-b)^2 else 0)
      (fun k _ => by split; exact sq_nonneg _; exact le_rfl) (mem_univ j)
  rw [h] at hle
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hle.antisymm (sq_nonneg _)))

theorem deficit_nn (v : J → ℝ) (i : Fin d) : 0 ≤ deficit c a v i :=
  add_nonneg (add_nonneg (sq_nonneg _) (err_nn c _ _ _)) (err_nn a _ _ _)

theorem deficit_value (v : J → ℝ) (i : Fin d) :
    deficit c a v i = f (deg c a i) - 2*D c a v i + (D c a v i)^2 +
      ss (sel c v i) + ss (sel a v i) := by
  have t (n : ℕ) (u : ℝ) :
      (u-f n)^2 - 2*unitPrice n*u + n*(unitPrice n)^2 = f n - 2*u + u^2 := by
    unfold f unitPrice
    field_simp
    ring
  unfold deficit
  rw [err_value,err_value,←t]
  simp only [D,deg,Nat.cast_add]
  ring

variable [LinearOrder J]

theorem deficit_sum {v : J → ℝ} (h : Solves (entry c a) v) :
    ∑ i, deficit c a v i = (∑ i, f (deg c a i)) - 2*∑ j, v j := by
  simp only [deficit_value,sum_add_distrib,sum_sub_distrib,←mul_sum,group_sq,sum_D]
  linarith only [solved_energy c a h]

theorem rigidity {v : J → ℝ} (h : Solves (entry c a) v)
    (eq : 2*(∑ j, v j) = ∑ i, f (deg c a i)) (j : J) :
    deg c a (c j) = deg c a (a j) := by
  have hz (i : Fin d) : deficit c a v i = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => deficit_nn c a v i)).mp
      ((deficit_sum c a h).trans (sub_eq_zero.mpr eq.symm)) i (mem_univ i)
  have zero (i : Fin d) :
      err c v i (unitPrice (deg c a i)) = 0 ∧ err a v i (unitPrice (deg c a i)) = 0 := by
    have p := hz i
    unfold deficit at p
    exact (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (err_nn _ _ _ _))
      (err_nn _ _ _ _)).mp p |>.imp_left fun he =>
      ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (err_nn _ _ _ _)).mp he).2
  have hc := err_eq c (zero (c j)).1 (j:=j) rfl
  have ha := err_eq a (zero (a j)).2 (j:=j) rfl
  have same := hc.symm.trans ha
  simp only [unitPrice,one_div,inv_inj,add_left_inj,Nat.cast_inj] at same
  exact same

def linear (q t : ℕ) := f q + ((t:ℝ)-q)/(((q:ℝ)+1)*(q+2))

theorem smooth (q t : ℕ) : f t ≤ linear q t ∧ (f t = linear q t → t=q ∨ t=q+1) := by
  have gap : linear q t - f t =
      (((t:ℝ)-q)*((t:ℝ)-(q+1)))/(((t:ℝ)+1)*(q+1)*(q+2)) := by
    unfold linear f
    field_simp
    ring
  constructor
  · apply sub_nonneg.mp
    rw [gap]
    apply div_nonneg _ (by positivity)
    rcases le_or_gt t q with h|h
    · have le : (t:ℝ) ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have le : (q:ℝ)+1 ≤ t := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact mul_nonneg (by linarith) (by linarith)
  intro h
  rw [h,sub_self,eq_comm,div_eq_zero_iff] at gap
  rcases gap with e|e
  · rcases mul_eq_zero.mp e with l|l
    · left; exact_mod_cast sub_eq_zero.mp l
    right; exact_mod_cast sub_eq_zero.mp l
  exact (ne_of_gt (by positivity)) e |>.elim

omit [LinearOrder J] in
theorem linear_sum (q r : ℕ) :
    ∑ i, linear q (deg c a i) = 2*F d q r +
      ((2*(Fintype.card J:ℝ) - (d*q+r:ℝ))/(((q:ℝ)+1)*(q+2))) := by
  have hs : ∑ i, (deg c a i:ℝ) = 2*(Fintype.card J:ℝ) := by exact_mod_cast deg_sum c a
  simp only [linear,sum_add_distrib,←sum_div,sum_sub_distrib,hs,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  unfold F f
  push_cast
  field_simp
  ring

theorem bound {v : J → ℝ} (h : Solves (entry c a) v)
    {q r : ℕ} (hsize : 2*Fintype.card J ≤ d*q+r) :
    (∑ j, v j) ≤ F d q r ∧
     ((∑ j, v j) = F d q r →
       2*Fintype.card J = d*q+r ∧
       (∀ i, deg c a i = q ∨ deg c a i = q+1) ∧
       ∀ j, deg c a (c j) = deg c a (a j)) := by
  have hle : 2*(∑ j, v j) ≤ ∑ i, f (deg c a i) := by
    apply sub_nonneg.mp
    rw [←deficit_sum c a h]
    exact sum_nonneg fun i _ => deficit_nn c a v i
  have point : ∀ i ∈ (univ : Finset (Fin d)), f (deg c a i) ≤ linear q (deg c a i) :=
    fun i _ => (smooth q _).1
  have mid := sum_le_sum point
  have hs : 2*(Fintype.card J:ℝ) ≤ d*q+r := by exact_mod_cast hsize
  have last : ∑ i, linear q (deg c a i) ≤ 2*F d q r := by
    rw [linear_sum c a q r]
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hs) (by positivity))
  refine ⟨by linarith only [hle,mid,last],fun e => ?_⟩
  have equal : (∑ i, linear q (deg c a i)) = 2*F d q r := by linarith only [e,hle,mid,last]
  have size : 2*(Fintype.card J:ℝ) = d*q+r := by
    rw [linear_sum c a q r,add_eq_left,div_eq_zero_iff] at equal
    exact sub_eq_zero.mp (equal.resolve_right (ne_of_gt (by positivity)))
  have exact_mid := (sum_eq_sum_iff_of_le point).mp (by linarith only [e,hle,mid,last])
  exact ⟨by exact_mod_cast size,fun i => (smooth q _).2 (exact_mid i (mem_univ _)),
    rigidity c a h (by linarith only [e,hle,mid,last])⟩

end BlueSkies.CoverageScales.Triples
