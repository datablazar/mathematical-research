module
public import BlueSkies.CoverageNextDeficit

/-! An actual simplex law from the complementary masses. Vertices supply
the rest of each coordinate budget. A triple uses at most three units of
the unnormalised probability mass. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {J : Type} [Fintype J]
variable {d : ℕ} (c a : J → Fin d)

abbrev Turn (J : Type) (d : ℕ) := Fin d ⊕ J

def route (h : J → ℝ) : Turn J d → Fin d → ℝ :=
  Sum.elim vertex (fun j i => h j * vertex (c j) i + (1-h j)*vertex (a j) i)

def uses (i : Fin d) : Turn J d → ℝ :=
  Sum.elim (fun k => vertex k i) (fun j => vertex (c j) i + vertex (a j) i)

def mass (v : J → ℝ) : Turn J d → ℝ :=
  Sum.elim (fun i => 2-D c a v i) v

def total (d : ℕ) (v : J → ℝ) := 2*(d:ℝ) - ∑ j, v j

omit [Fintype J] in
theorem route_mem {h : J → ℝ} (nn : ∀ j, 0 ≤ h j) (half : ∀ j, h j ≤ 1/2) (x : Turn J d) :
    route c a h x ∈ simplex (Fin d) := by
  rcases x with k|j
  · exact vertex_mem _
  exact convex_simplex _ (vertex_mem (c j)) (vertex_mem (a j))
    (nn j) (by linarith [half j]) (by ring)

omit [Fintype J] in
theorem uses_nn (i : Fin d) (x : Turn J d) : 0 ≤ uses c a i x := by
  rcases x with k|j <;> simp only [uses,Sum.elim_inl,Sum.elim_inr,vertex] <;>
    split_ifs <;> norm_num

omit [Fintype J] in
theorem uses_le (h : J → ℝ) (i : Fin d) (x : Turn J d) :
    bit (0 < route c a h x i) ≤ uses c a i x := by
  by_cases p : 0 < route c a h x i
  case neg => rw [no p]; exact uses_nn _ _ _ _
  rw [yes p]
  rcases x with k|j <;> simp only [uses,route,Sum.elim_inl,Sum.elim_inr,vertex] at * <;>
    split_ifs at * <;> norm_num at *

theorem mass_sum (v : J → ℝ) : ∑ z, mass c a v z = total d v := by
  simp only [Fintype.sum_sum_type,mass,Sum.elim_inl,Sum.elim_inr,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_D,total]
  ring

theorem uses_sum (v : J → ℝ) (i : Fin d) : ∑ z, mass c a v z * uses c a i z = 2 := by
  simp only [Fintype.sum_sum_type,mass,uses,Sum.elim_inl,Sum.elim_inr,
    vertex,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
  unfold D wt sel
  ring

variable [LinearOrder J] {c a} {v : J → ℝ}

theorem total_pos [NeZero d] (h : Solves (entry c a) v) : 0 < total d v := by
  have le : (∑ i, D c a v i) ≤ ∑ _ : Fin d, (1:ℝ) :=
    sum_le_sum fun i _ => incident_le c a h i
  simp only [sum_D,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at le
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  unfold total
  linarith

theorem mass_nn (h : Solves (entry c a) v) (z : Turn J d) :
    0 ≤ mass c a v z := by
  rcases z with i|j
  · change 0 ≤ 2-D c a v i
    linarith [incident_le c a h i]
  exact (h j).1

def mixture [NeZero d] (h : Solves (entry c a) v) : Law (Turn J d) where
  p z := mass c a v z / total d v
  ok := by
    refine ⟨fun z => div_nonneg (mass_nn h z) (total_pos h).le,?_⟩
    rw [←sum_div,mass_sum,div_self (total_pos h).ne']

theorem coordinate [NeZero d] (h : Solves (entry c a) v) (s : J → ℝ) (i : Fin d) :
    prob (mixture h) (fun x => 0 < route c a s x i) ≤ 2/total d v := by
  refine (compare (mixture h) (uses_le c a s i)).trans_eq ?_
  simp only [mixture,div_mul_eq_mul_div,←sum_div,uses_sum]

variable (c a)

def rebate (j : J) : Turn J d → ℝ := Sum.elim (fun _ => 0) (entry c a j)

theorem cost_le (h : Solves (entry c a) v) (j : J) :
    ∑ z, mass c a v z * (uses c a (c j) z + uses c a (a j) z - rebate c a j z) ≤ 3 := by
  have saved : ∑ z, mass c a v z * rebate c a j z = mul (entry c a) v j := by
    simp only [Fintype.sum_sum_type,mass,rebate,Sum.elim_inl,Sum.elim_inr,mul_zero,
      sum_const_zero,zero_add,mul]
    exact sum_congr rfl fun k _ => mul_comm _ _
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,uses_sum,saved]
  linarith [(h j).2.1]

omit [Fintype J] in
theorem cost_eq (j t : J) :
    uses c a (c j) (.inr t) + uses c a (a j) (.inr t) - rebate c a j (.inr t) =
      bit (j < t ∧ c t = c j) + bit (a t = c j) + bit (t < j ∧ a t = a j) := by
  have one (u k : J) (i l : Fin d) :
      vertex i l = (if u ≤ k ∧ i=l then 1 else 0) + bit (k < u ∧ i=l) := by
    rcases le_or_gt u k with e|e
    · simp [e,e.not_gt,vertex,bit]
    simp [e,e.not_ge,vertex,bit]
  have eq : vertex (a t) (c j) = bit (a t=c j) := by simp [vertex,bit]
  simp only [uses,rebate,Sum.elim_inr,entry,one t j (c t) (c j),one j t (a t) (a j),eq]
  unfold vertex
  ring

omit [Fintype J] in
theorem conflict {s : J → ℝ} (nn : ∀ j, 0 ≤ s j) (half : ∀ j, s j ≤ 1/2)
    (mono : Monotone s) (distinct : ∀ j, c j ≠ a j)
    {A : Finset (Fin d)} {sl : Fin d → ℝ} (j : J)
    (sub : ∀ i ∈ A, i = c j ∨ i = a j)
    (lo : s j ≤ sl (c j)) (hi : 1-s j ≤ sl (a j)) (x : Turn J d) :
    bit (Hit A sl (route c a s x)) ≤
      uses c a (c j) x + uses c a (a j) x - rebate c a j x := by
  rcases x with i|t
  · simp only [rebate,Sum.elim_inl,sub_zero]
    have nc := uses_nn c a (c j) (.inl i)
    have na := uses_nn c a (a j) (.inl i)
    by_cases hit : Hit A sl (route c a s (.inl i))
    case neg => rw [no hit]; exact add_nonneg nc na
    rw [yes hit]
    obtain ⟨k,hk,hv⟩ := hit
    rcases sub k hk with rfl|rfl
    · have p := uses_le c a s (c j) (.inl i)
      rw [yes ((nn j).trans_lt (lo.trans_lt hv))] at p
      linarith
    have p := uses_le c a s (a j) (.inl i)
    have hpos : 0 < route c a s (.inl i) (a j) := by linarith [half j]
    rw [yes hpos] at p
    linarith
  rw [cost_eq]
  by_cases hit : Hit A sl (route c a s (.inr t))
  case neg => rw [no hit]; exact add_nonneg (add_nonneg (Laws.nn _) (Laws.nn _)) (Laws.nn _)
  rw [yes hit]
  obtain ⟨k,hk,hv⟩ := hit
  rcases sub k hk with rfl|rfl
  · by_cases ea : a t = c j
    · rw [yes ea]
      exact (le_add_of_nonneg_left (Laws.nn _)).trans (le_add_of_nonneg_right (Laws.nn _))
    by_cases ec : c t = c j
    case neg =>
      simp [route,vertex,ec,ea] at hv
      linarith [nn j]
    simp [route,vertex,ec,ea] at hv
    have lt : j < t := lt_of_not_ge fun e => hv.not_ge ((mono e).trans lo)
    rw [yes (show j < t ∧ c t = c j from ⟨lt,ec⟩)]
    exact (le_add_of_nonneg_right (Laws.nn _)).trans (le_add_of_nonneg_right (Laws.nn _))
  by_cases ea : a t = a j
  case neg =>
    simp [route,vertex,ea] at hv
    split at hv <;> linarith [half j,half t]
  have ec : c t ≠ a j := fun e => distinct t (e.trans ea.symm)
  simp [route,vertex,ec,ea] at hv
  have lt : t < j := lt_of_not_ge fun e => hv.not_ge
    ((sub_le_sub_left (mono e) 1).trans hi)
  rw [yes (show t < j ∧ a t = a j from ⟨lt,ea⟩)]
  exact le_add_of_nonneg_left (add_nonneg (Laws.nn _) (Laws.nn _))

theorem joint [NeZero d] (h : Solves (entry c a) v) {s : J → ℝ}
    (nn : ∀ j, 0 ≤ s j) (half : ∀ j, s j ≤ 1/2)
    (mono : Monotone s) (distinct : ∀ j, c j ≠ a j)
    {A : Finset (Fin d)} {sl : Fin d → ℝ} (j : J)
    (sub : ∀ i ∈ A, i = c j ∨ i = a j)
    (lo : s j ≤ sl (c j)) (hi : 1-s j ≤ sl (a j)) :
    prob (mixture h) (fun x => Hit A sl (route c a s x)) ≤ 3/total d v := by
  apply (compare (mixture h) (conflict c a nn half mono distinct j sub lo hi)).trans
  simp only [mixture,div_mul_eq_mul_div,←sum_div]
  exact div_le_div_of_nonneg_right (cost_le c a h j) (total_pos h).le

end BlueSkies.CoverageScales.Triples
