module
public import BlueSkies.CoverageNextComplement

/-! The triangular savings matrix is strongly monotone. Its complementary
solution has total incident mass at most one at each position. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples
open Finset Duality Laws
open scoped Classical

variable {J : Type} [Fintype J]
variable {d : ℕ} (c a : J → Fin d)

def sel (c : J → Fin d) (v : J → ℝ) (i : Fin d) (j : J) :=
  if c j = i then v j else 0

def wt (c : J → Fin d) (v : J → ℝ) (i : Fin d) := ∑ j, sel c v i j

def D (c a : J → Fin d) (v : J → ℝ) (i : Fin d) := wt c v i + wt a v i

theorem wt_sum (v : J → ℝ) : ∑ i, wt c v i = ∑ j, v j := by
  unfold wt
  rw [sum_comm]
  simp [sel]

theorem sum_D (v : J → ℝ) : ∑ i, D c a v i = 2*∑ j, v j := by
  simp only [D,sum_add_distrib,wt_sum,two_mul]

theorem group (v : J → ℝ) (p : Fin d → J → ℝ) :
    ∑ j, v j * p (c j) j = ∑ i, ∑ j, sel c v i j * p i j := by
  rw [sum_comm (s:=univ) (t:=univ)]
  simp [sel,ite_mul]

theorem group_sq (v : J → ℝ) : ∑ i, ss (sel c v i) = ss v := by
  unfold ss
  rw [sum_comm]
  simp [sel,ite_pow]

theorem wt_nn {v : J → ℝ} (nn : ∀ j, 0 ≤ v j) (i : Fin d) :
    0 ≤ wt c v i := sum_nonneg fun j _ => by unfold sel; split <;> simp [nn]

variable [LinearOrder J]

def early (v : J → ℝ) (j : J) := ∑ k, if k ≤ j then v k else 0

def late (v : J → ℝ) (j : J) := ∑ k, if j ≤ k then v k else 0

theorem triangular (v : J → ℝ) :
    (∑ j, v j * early v j) = ((∑ j, v j)^2 + ss v)/2 ∧
    (∑ j, v j * late v j) = ((∑ j, v j)^2 + ss v)/2 := by
  have symm : (∑ j, v j * early v j) = ∑ j, v j * late v j := by
    simp only [early,late,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split <;> ring
  have both : (∑ j, v j * early v j) + (∑ j, v j * late v j) =
      (∑ j, v j)^2 + ss v := by
    rw [pow_two,sum_mul_sum]
    unfold early late ss
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [show v j ^ 2 = ∑ k, if k=j then v j ^ 2 else 0 by simp,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases lt_trichotomy k j with h|h|h
    · simp [h.le,h.not_ge,h.ne]
    · simp [h,pow_two]
    · simp [h.le,h.not_ge,h.ne']
  constructor <;> linarith only [symm,both]

def entry (j k : J) : ℝ :=
  (if c k = a j then 1 else 0) +
  (if k ≤ j ∧ c k = c j then 1 else 0) +
  (if j ≤ k ∧ a k = a j then 1 else 0)

theorem savings (v : J → ℝ) (j : J) :
    mul (entry c a) v j = wt c v (a j) + early (sel c v (c j)) j + late (sel a v (a j)) j := by
  unfold mul wt early late
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp [entry,sel,add_mul,ite_mul,ite_and]

theorem energy (v : J → ℝ) :
    ∑ j, v j * mul (entry c a) v j = (∑ i, (D c a v i)^2)/2 + ss v := by
  have cross : (∑ j, v j * wt c v (a j)) = ∑ i, wt a v i * wt c v i := by
    rw [group a v (fun i _ => wt c v i)]
    simp only [wt,sum_mul]
  have lo : (∑ j, v j * early (sel c v (c j)) j)
      = ∑ i, ((wt c v i)^2 + ss (sel c v i))/2 := by
    rw [group c v (fun i => early (sel c v i))]
    exact sum_congr rfl fun i _ => (triangular _).1
  have hi : (∑ j, v j * late (sel a v (a j)) j)
      = ∑ i, ((wt a v i)^2 + ss (sel a v i))/2 := by
    rw [group a v (fun i => late (sel a v i))]
    exact sum_congr rfl fun i _ => (triangular _).2
  simp only [savings,mul_add,sum_add_distrib,cross,lo,hi]
  rw [show ss v = ((∑ i, ss (sel c v i)) + ∑ i, ss (sel a v i))/2 by
    simp only [group_sq]; ring]
  simp only [sum_div,←sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold D; ring

theorem exists_unique : ∃! v, Solves (entry c a) v := by
  apply complement
  · intro j k
    unfold entry
    split_ifs <;> norm_num
  · intro j
    simp [entry]
    split <;> norm_num
  intro v
  rw [energy]
  exact le_add_of_nonneg_left (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

omit [Fintype J] [LinearOrder J] in
theorem sel_nn {v : J → ℝ} (nn : ∀ j, 0 ≤ v j) (i : Fin d) (j : J) :
    0 ≤ sel c v i j := by unfold sel; split <;> simp [nn]

theorem incident_le {v : J → ℝ} (h : Solves (entry c a) v) (i : Fin d) : D c a v i ≤ 1 := by
  have nn : ∀ j, 0 ≤ v j := fun j => (h j).1
  let incoming := univ.filter fun j => a j = i ∧ 0 < v j
  let outgoing := univ.filter fun j => c j = i ∧ 0 < v j
  unfold D
  by_cases ha : incoming.Nonempty
  · obtain ⟨j,hj,hmin⟩ := exists_min_image incoming id ha
    obtain ⟨e,p⟩ := (mem_filter.mp hj).2
    have eq : late (sel a v i) j = wt a v i := by
      apply sum_congr rfl
      intro k _
      by_cases le : j ≤ k
      · rw [ite_eq_left le]
      rw [ite_eq_right le]
      unfold sel
      split
      next he =>
        exact (nn k).eq_or_lt.resolve_right fun hp =>
          le (hmin k (mem_filter.mpr ⟨mem_univ _,he,hp⟩))
      exact rfl
    have cost := (h j).2.2 p
    rw [savings,e,eq] at cost
    have f : 0 ≤ early (sel c v (c j)) j :=
      sum_nonneg fun k _ => by split; exact sel_nn c nn _ _; exact le_rfl
    linarith
  have zero : wt a v i = 0 := by
    apply sum_eq_zero
    intro j _
    unfold sel
    split
    next he => exact ((nn j).eq_or_lt.resolve_right fun hp =>
      ha ⟨j,mem_filter.mpr ⟨mem_univ _,he,hp⟩⟩).symm
    exact rfl
  rw [zero,add_zero]
  by_cases hc : outgoing.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image outgoing id hc
    obtain ⟨e,p⟩ := (mem_filter.mp hj).2
    have eq : early (sel c v i) j = wt c v i := by
      apply sum_congr rfl
      intro k _
      by_cases le : k ≤ j
      · rw [ite_eq_left le]
      rw [ite_eq_right le]
      unfold sel
      split
      next he =>
        exact (nn k).eq_or_lt.resolve_right fun hp =>
          le (hmax k (mem_filter.mpr ⟨mem_univ _,he,hp⟩))
      exact rfl
    have cost := (h j).2.2 p
    rw [savings,e,eq] at cost
    have f : 0 ≤ late (sel a v (a j)) j :=
      sum_nonneg fun k _ => by split; exact sel_nn a nn _ _; exact le_rfl
    linarith [wt_nn c nn (a j)]
  have z : wt c v i = 0 := by
    apply sum_eq_zero
    intro j _
    unfold sel
    split
    next he => exact ((nn j).eq_or_lt.resolve_right fun hp =>
      hc ⟨j,mem_filter.mpr ⟨mem_univ _,he,hp⟩⟩).symm
    exact rfl
  rw [z]
  norm_num

theorem solved_energy {v : J → ℝ} (h : Solves (entry c a) v) :
    ∑ j, v j = (∑ i, (D c a v i)^2)/2 + ss v := by
  rw [←energy]
  apply sum_congr rfl
  intro j _
  rcases (h j).1.eq_or_lt with hj|hj
  · rw [←hj,zero_mul]
  rw [(h j).2.2 hj,mul_one]

end BlueSkies.CoverageScales.Triples
