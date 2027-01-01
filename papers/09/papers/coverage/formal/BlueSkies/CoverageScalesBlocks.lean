module
public import BlueSkies.CoverageScalesHall

/-! The extremal row family. Consecutive blocks are built explicitly on
the finite cyclic group, including the full-cycle case. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} [NeZero d]

def block (a : ℕ) (c : Fin d) : Finset (Fin d) :=
  univ.filter fun i => (i-c).val < a

omit [NeZero d] in
theorem mem_block (c i : Fin d) : i ∈ block a c ↔ (i-c).val < a := by
  simp [block]

theorem start_mem (ha : 2 ≤ a) (c : Fin d) : c ∈ block a c := by
  simpa [mem_block] using (show 0 < a by omega)

omit [NeZero d] in
theorem perm_card (had : a ≤ d) (f : Equiv.Perm (Fin d)) :
    (univ.filter fun i => (f i).val < a).card = a := by
  refine (card_bij (t:=range a) (fun i _ => (f i).val) ?_ ?_ ?_).trans (card_range a)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ k _ he
    exact f.injective (Fin.ext he)
  · intro b hb
    have he := mem_range.mp hb
    let j : Fin d := ⟨b,he.trans_le had⟩
    refine ⟨f.symm j,?_,?_⟩
    · simpa [j] using he
    · simp [j]

theorem block_card (had : a ≤ d) (c : Fin d) : (block a c).card = a :=
  perm_card had (Equiv.subRight c)

theorem starts_card (had : a ≤ d) (i : Fin d) :
    (univ.filter fun c => i ∈ block a c).card = a := by
  simp only [mem_block]
  exact perm_card had (Equiv.subLeft i)

theorem boundary_block (sz : Size d w a) (c : Fin d) :
    (boundary (block a c)).card = w := by
  have ha := sz.bounds.1.trans sz.bounds.2.1
  have h := block_card ha c
  rcases sz.shape with ⟨hw,hd⟩|⟨hw,hd⟩
  · have sub : boundary (block a c) ⊆ block (a+1) c := by
      intro k hk
      rw [mem_block]
      rcases mem_union.mp hk with hi|hi
      · exact (mem_block _ _).mp hi |>.trans (Nat.lt_succ_self _)
      obtain ⟨i,hic,rfl⟩ := mem_image.mp hi
      have e := (mem_block _ _).mp hic
      rw [show i+1-c = i-c+1 by rw [add_sub_right_comm],Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt
        (show 1 < d by omega)]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    have ne : block a c ≠ univ := by
      intro he
      rw [he,card_univ,Fintype.card_fin] at h
      omega
    have lo := boundary_growth ⟨c,start_mem sz.lower c⟩ ne
    have hi := card_le_card sub
    rw [block_card (by omega)] at hi
    omega
  · have lo := card_le_card (show block a c ⊆ boundary (block a c) from
        fun _ h => (in_boundary h).1)
    have hi := card_le_univ (boundary (block a c))
    rw [Fintype.card_fin] at hi
    omega

structure Separated (d : ℕ) (h : Fin M → ℝ) : Prop extends Scales h where
  tiny : ∀ j, h j * d < 1
  gap : ∀ i j, i < j → ((d:ℝ)-1)^2 * h i < h j

omit [NeZero d] in
theorem separated_exists (hd : 3 ≤ d) (M : ℕ) :
    ∃ h : Fin M → ℝ, Separated d h := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  let b : ℝ := ((d:ℝ)-1)^2 + 1
  let q : ℝ := b^M * d
  let h (j : Fin M) := b^j.val / q
  have hb : 1 < b := by unfold b; nlinarith
  have hd0 : (0:ℝ) < d := by linarith
  have hp : 0 < b := by linarith
  have hq : 0 < q := mul_pos (pow_pos hp _) hd0
  have pos (j : Fin M) : 0 < h j := div_pos (pow_pos hp _) hq
  have tiny (j : Fin M) : h j * d < 1 := by
    unfold h
    rw [div_mul_eq_mul_div,div_lt_iff₀ hq,one_mul]
    exact mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hb j.isLt) hd0
  refine ⟨h,⟨⟨pos,?_,?_⟩,tiny,?_⟩⟩
  · intro j
    nlinarith [pos j,tiny j]
  · intro i j he
    exact (div_lt_div_iff_of_pos_right hq).mpr (pow_lt_pow_right₀ hb he)
  · intro i j hij
    unfold h
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hq]
    have he : b^(i.val+1) ≤ b^j.val := pow_le_pow_right₀ hb.le (show i.val + 1 ≤ j.val from hij)
    rw [pow_succ] at he
    apply lt_of_lt_of_le _ he
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left (by unfold b; linarith) (pow_pos hp _)

def hard (t : ℝ) (c i : Fin d) : ℝ :=
  if c=i then t else 1-t/((d:ℝ)-1)

omit [NeZero d] in
theorem base_estimates (hd : 3 ≤ d) {t : ℝ} (hp : 0 < t) (hu : t ≤ 1/2) :
    0 < t / ((d:ℝ)-1) ∧ t / ((d:ℝ)-1) < t ∧ t ≤ 1-t/((d:ℝ)-1) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have den : 1 < (d:ℝ)-1 := by linarith
  have half := div_lt_self hp den
  exact ⟨div_pos hp (by linarith),half,by linarith⟩

omit [NeZero d] in
theorem hard_bounds (hd : 3 ≤ d) {t : ℝ} (hp : 0 < t) (hu : t ≤ 1/2)
    (c i : Fin d) : t ≤ hard t c i ∧ hard t c i ≤ 1-t/((d:ℝ)-1) := by
  have e := (base_estimates hd hp hu).2.2
  unfold hard
  split <;> exact ⟨by first | assumption | exact le_rfl,by first | assumption | exact le_rfl⟩

omit [NeZero d] in
theorem hard_sep (hd : 3 ≤ d) {t : ℝ} (hp : 0 < t) (hu : t ≤ 1/2)
    (c i k : Fin d) (hik : i ≠ k) : 1 < hard t c i + hard t c k := by
  have e := (base_estimates hd hp hu).2.1
  unfold hard
  split_ifs with h g g <;> first | exact (hik (h.symm.trans g)).elim | linarith

theorem hard_row (sz : Size d w a) {h : Fin M → ℝ} (hs : Scales h)
    (j : Fin M) (c : Fin d) : Row w h (block a c) (hard (h j) c) := by
  have lo (i) := (hard_bounds sz.dim (hs.pos j) (hs.half j) c i).1
  exact ⟨(boundary_block sz c).le,fun i _ => (hs.pos j).le.trans (lo i),
    fun i _ k _ he => (hard_sep sz.dim (hs.pos j) (hs.half j) c i k he).le,
    fun _ _ => ⟨j,fun i _ => lo i,.inr ⟨c,start_mem sz.lower c,by simp [hard]⟩⟩⟩

theorem anchor_row (sz : Size d w a) (h : Fin M → ℝ) (i : Fin d) :
    Row w h {i} (fun _ => 0) := by
  refine ⟨?_,by simp,?_,?_⟩
  · have hc := card_union_le ({i} : Finset (Fin d)) (({i} : Finset (Fin d)).image fun j => j+1)
    have hn := sz.bounds.1
    have ht := sz.lower
    simpa [boundary] using hc.trans (by simp; omega : _ ≤ w)
  · intro j hj k hk hne
    exact (hne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim
  · simp

end BlueSkies.CoverageScales
