module
public import BlueSkies.Patterns

/-! A direct quadratic LP. Round two coordinates upwards to their next
thresholds, truncating the second at the remaining mass. The third
coordinate only decreases. -/
@[expose] public section
noncomputable section
namespace BlueSkies.Grid
open Geometry Labels Laws Duality Words
open scoped Classical

variable {m : ℕ}
abbrev Index (m : ℕ) := Option (Option (Fin m))
abbrev Nodes (m : ℕ) := Index m × Index m

theorem count (m : ℕ) : Fintype.card (Nodes m) = (m+2)^2 := by
  simp [Nodes,Index,pow_two,Nat.add_assoc]

def knot (s : Table m) (i : Col) : Index m → ℝ
  | none => 0
  | some none => 1
  | some (some j) => min 1 (max 0 (s j i))

theorem knot_bounds (s : Table m) (i : Col) (k : Index m) :
    0 ≤ knot s i k ∧ knot s i k ≤ 1 := by
  rcases k with _|(_|k) <;> simp [knot]

def point (s : Table m) (p : Nodes m) : Angle :=
  let u := knot s 0 p.1
  let v := min (knot s 1 p.2) (1-u)
  ⟨![u,v,1-u-v],by
    have h := knot_bounds s 0 p.1
    have e := knot_bounds s 1 p.2
    have hu : u ≤ 1 := h.2
    have hv : v ≤ 1-u := min_le_right _ _
    constructor
    · intro i
      fin_cases i
      · exact h.1
      · exact le_min e.1 (by linarith)
      · exact sub_nonneg.mpr hv
    · rw [Fin.sum_univ_three]
      change u+v+(1-u-v) = 1; ring⟩

theorem next (s : Table m) (x : Angle) (i : Col) :
    ∃ k, x.val i ≤ knot s i k ∧
      (x.val i = 0 → knot s i k = 0) ∧
      ∀ j, x.val i ≤ s j i → knot s i k ≤ s j i := by
  let S := Finset.univ.filter fun k => x.val i ≤ knot s i k
  have ne : S.Nonempty := ⟨some none,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Slacks.coord_le x i⟩⟩
  obtain ⟨k,he,h⟩ := Finset.exists_min_image S (knot s i) ne
  refine ⟨k,(Finset.mem_filter.mp he).2,?_,?_⟩
  · intro e
    exact le_antisymm (h none (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.le⟩))
      (knot_bounds s i k).1
  · intro j hj
    have h0 := (x.property.1 i).trans hj
    have hl : x.val i ≤ knot s i (some (some j)) :=
      le_min (Slacks.coord_le x i) (hj.trans (le_max_right _ _))
    exact (h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)).trans
      ((min_le_right _ _).trans (max_le h0 le_rfl))

theorem round (s : Table m) (x : Angle) :
    ∃ p, ∀ k, fee s (point s p) k ≤ fee s x k := by
  obtain ⟨i,hi,zi,si⟩ := next s x 0
  obtain ⟨j,hj,zj,sj⟩ := next s x 1
  let y := point s (i,j)
  have e := x.property.2
  rw [Fin.sum_univ_three] at e
  have h2 : y.val 2 ≤ x.val 2 := by
    change 1-knot s 0 i-min (knot s 1 j) (1-knot s 0 i) ≤ x.val 2
    rw [min_def]; split <;> linarith [x.property.1 2]
  have h0 (k : Col) (h : x.val k = 0) : y.val k ≤ 0 := by
    fin_cases k
    · exact (zi h).le
    · exact (min_le_left _ _).trans (zj h).le
    · exact h2.trans_eq h
  have hf (l) (h : fits s l x.val) : fits s l y.val := by
    intro k
    fin_cases k
    · exact si l (h 0)
    · exact (min_le_left _ _).trans (sj l (h 1))
    · exact h2.trans (h 2)
  refine ⟨(i,j),?_⟩
  rintro (k|l)
  · by_cases g : 0 < x.val k
    · rw [Patterns.axis_fee s k x,yes g]; exact one_fee _ _ _
    · have hz := h0 k (le_antisymm (le_of_not_gt g) (x.property.1 k))
      rw [Patterns.axis_fee s k x,no g,Patterns.axis_fee,no (not_lt.mpr hz)]
  · by_cases g : fits s l x.val
    · rw [zero_fee g,zero_fee (hf l g)]
    · have h : fee s x (.inr l) = 1 := by simp [fee,g]
      rw [h]; exact one_fee _ _ _

theorem quadratic (s : Table m) (L : ℝ) :
    Works s L ↔ Feasible (fun p => fee s (point s p)) capacity L := by
  constructor
  · rintro ⟨I,fi,p,⟨hp,he⟩,f,hf⟩
    choose r hr using fun i => round s (f i)
    let q (u : Nodes m) := ∑ i, if r i = u then p i else 0
    refine ⟨q,⟨fun u => Finset.sum_nonneg (fun i _ => ?_),?_⟩,?_⟩
    · split; exact hp _; exact le_rfl
    · unfold q; rw [Finset.sum_comm]; simpa using he
    · intro k
      simp only [q,Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
        mul_le_mul_of_nonneg_left (hr i k) (hp i))).trans (hf k)
  · rintro ⟨p,hp,h⟩
    exact ⟨Nodes m,inferInstance,p,hp,point s,h⟩


open Intervals Slacks Patterns
variable {R : Type} [Fintype R] {E : Mask R} {B : Bands R} {a : Vec}

/-- The LP tests exactly the original interval table after choosing the
orientation with positive lower-bound sum. No dummy rows are needed. -/
theorem table (n : Normal E B a) (σ : Fin m ≃ Interior E B a) (L : ℝ) :
    let s := fun j => slack E B a (σ j).val
    Covered E B L ↔ Feasible (fun p => fee s (point s p)) capacity L := by
  intro s
  rw [← quadratic,Slacks.equivalent n]
  constructor
  · rintro ⟨I,fi,μ,f,h⟩
    refine ⟨I,fi,μ.p,μ.ok,f,?_⟩
    rintro (i|j)
    · simp only [axis_fee,capacity,Sum.elim_inl]
      exact (h.coord i).trans_eq (mul_comm _ _)
    · have e : s j = slack E B a (σ j).val := rfl
      simp only [row_fee e,capacity,Sum.elim_inr]
      exact (h.row _ (σ j).property).trans_eq (mul_comm _ _)
  · rintro ⟨I,fi,p,hp,f,h⟩
    let μ : Law I := ⟨p,hp⟩
    refine ⟨I,fi,μ,f,?_,?_⟩
    · intro i
      have hf := h (.inl i)
      simp only [axis_fee,capacity,Sum.elim_inl] at hf
      exact hf.trans_eq (mul_comm _ _)
    · intro r hr
      obtain ⟨j,he⟩ := σ.surjective ⟨r,hr⟩
      have e : s j = slack E B a r := by simp [s,he]
      have hf := h (.inr j)
      simp only [row_fee e,capacity,Sum.elim_inr] at hf
      exact hf.trans_eq (mul_comm _ _)

end BlueSkies.Grid
