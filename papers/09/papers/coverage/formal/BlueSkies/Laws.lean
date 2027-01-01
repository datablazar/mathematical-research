module
public import BlueSkies.Geometry
public import BlueSkies.Triangle

/-! Atomic probability spaces, simultaneous coin draws and fractional
conflict allocation. All weights and all random coordinates are real. -/
@[expose] public section
noncomputable section
namespace BlueSkies.Laws
open Geometry Labels Duality
open scoped Classical

structure Law (I : Type) [Fintype I] where
  p : I → ℝ
  ok : p ∈ simplex I

def bit (E : Prop) : ℝ := if E then 1 else 0

@[simp] lemma yes {E : Prop} (h : E) : bit E = 1 := ite_eq_left h
@[simp] lemma no {E : Prop} (h : ¬ E) : bit E = 0 := ite_eq_right h
lemma nn (E : Prop) : 0 ≤ bit E := by unfold bit; split <;> norm_num
lemma unit_bound (E : Prop) : bit E ≤ 1 := by unfold bit; split <;> norm_num

variable {I K : Type} [Fintype I] [Fintype K]

def prob (μ : Law I) (A : I → Prop) := ∑ i, μ.p i * bit (A i)

theorem compare (μ : Law I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    (∑ i, μ.p i * f i) ≤ ∑ i, μ.p i * g i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.ok.1 i)

theorem nonneg (μ : Law I) (A : I → Prop) : 0 ≤ prob μ A :=
  Finset.sum_nonneg fun i _ => mul_nonneg (μ.ok.1 i) (nn _)

theorem mono (μ : Law I) {A B : I → Prop} (h : ∀ i, A i → B i) :
    prob μ A ≤ prob μ B := by
  apply compare
  intro i
  by_cases ha : A i
  · simp only [yes ha,yes (h i ha),le_refl]
  · rw [no ha]; exact nn _

theorem union (μ : Law I) {A B C : I → Prop} (h : ∀ i, A i → B i ∨ C i) :
    prob μ A ≤ prob μ B + prob μ C := by
  unfold prob
  simp only [←Finset.sum_add_distrib,←mul_add]
  apply compare
  intro i
  by_cases ha : A i
  · rw [yes ha]
    rcases h i ha with hb|hc
    · rw [yes hb]; exact le_add_of_nonneg_right (nn _)
    · rw [yes hc]; exact le_add_of_nonneg_left (nn _)
  · rw [no ha]; exact add_nonneg (nn _) (nn _)

theorem triple_union (μ : Law I) {A B C D : I → Prop}
    (h : ∀ i, A i → B i ∨ C i ∨ D i) : prob μ A ≤ prob μ B + prob μ C + prob μ D := by
  rw [add_assoc]
  apply le_trans (union μ (B:=B) (C:=fun i => C i ∨ D i) h)
  exact add_le_add le_rfl (union μ (fun i e => e))

theorem disjoint_sum (μ : Law I) {A B C D : I → Prop}
    (h : ∀ i, A i ∨ B i ∨ C i → D i)
    (f : ∀ i, ¬ (A i ∧ B i) ∧ ¬ (B i ∧ C i) ∧ ¬ (A i ∧ C i)) :
    prob μ A + prob μ B + prob μ C ≤ prob μ D := by
  unfold prob
  simp only [←Finset.sum_add_distrib,←mul_add]
  apply compare
  intro i
  have hd := h i
  have he := f i
  unfold bit
  grind

/-- Distribution of a family of independent coins. True selects the
first endpoint of an ordered edge. -/
structure Coins (K : Type) where
  t : K → ℝ
  ok : ∀ k, 0 ≤ t k ∧ t k ≤ 1

def wt (c : Coins K) (k : K) (u : Bool) := if u then c.t k else 1-c.t k

omit [Fintype K] in
theorem wt_sum (c : Coins K) (k : K) : ∑ u, wt c k u = 1 := by
  simp [wt]

def toss [DecidableEq K] (c : Coins K) : Law (K → Bool) where
  p f := ∏ k, wt c k (f k)
  ok := by
    constructor
    · intro f
      apply Finset.prod_nonneg
      intro k _
      unfold wt
      split
      · exact (c.ok k).1
      · exact sub_nonneg.mpr (c.ok k).2
    · simpa only [wt_sum,Finset.prod_const_one] using (Fintype.prod_sum (wt c)).symm

theorem toss_marginal [DecidableEq K] (c : Coins K) (k : K) (u : Bool) :
    prob (toss c) (fun f => f k = u) = wt c k u := by
  let g (l : K) (v : Bool) := wt c l v * (if k=l then bit (v=u) else 1)
  have e (f : K → Bool) : (toss c).p f * bit (f k = u) = ∏ l, g l (f l) := by
    unfold g
    rw [Finset.prod_mul_distrib,Finset.prod_ite_eq,ite_eq_left (Finset.mem_univ _)]
    rfl
  unfold prob
  simp_rw [e]
  rw [← Fintype.prod_sum, Finset.prod_eq_single k]
  · cases u <;> simp [g,bit]
  · intro l _ h
    simpa [g,Ne.symm h] using wt_sum c l
  · simp

def extend (μ : Law I) (ν : Law K) : Law (I × K) where
  p x := μ.p x.1 * ν.p x.2
  ok := by
    refine ⟨fun x => mul_nonneg (μ.ok.1 _) (ν.ok.1 _),?_⟩
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ν.ok.2,mul_one,μ.ok.2]

theorem factor (μ : Law I) (ν : Law K) (A : I → Prop) (B : K → Prop) :
    prob (extend μ ν) (fun x => A x.1 ∧ B x.2) = prob μ A * prob ν B := by
  unfold prob
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : bit (A i ∧ B k) = bit (A i) * bit (B k) := by
    by_cases a : A i <;> by_cases b : B k <;> simp [bit,a,b]
  simp only [extend,h]
  ring


theorem fractions {a x : ℝ} (h : 0 ≤ x) (u : x ≤ a) :
    0 ≤ x / a ∧ x / a ≤ 1 ∧ a * (x / a) = x ∧ a * (1 - x / a) = a-x := by
  rcases (h.trans u).eq_or_lt with h0|h0
  · have e : x = 0 := by linarith
    simp [←h0,e]
  · have e := mul_div_cancel₀ x h0.ne'
    exact ⟨div_nonneg h h0.le,(div_le_one h0).mpr u,e,by rw [mul_sub,mul_one,e]⟩

/-- Edge k goes from k to k+1. Coin k is used to choose which endpoint
to drop if that edge conflicts. Its bias need not depend on the atom. -/
theorem row_coins {a : Vec} {L : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, a i ≤ 2*L) (h : a 0 + a 1 + a 2 ≤ 3*L) :
    ∃ c : Coins Col, ∀ i, a i * c.t i + a (i+2) * (1-c.t (i+2)) ≤ L := by
  obtain ⟨x,y,z,⟨hl1,hu1⟩,⟨hl2,hu2⟩,⟨hl3,hu3⟩,q,r,s⟩ :=
    (Triangle.orientation (ha 0) (ha 1) (ha 2)).mp ⟨hb _,hb _,hb _,h⟩
  obtain ⟨x1,x2,x3,x4⟩ := fractions hl1 hu1
  obtain ⟨y1,y2,y3,y4⟩ := fractions hl2 hu2
  obtain ⟨z1,z2,z3,z4⟩ := fractions hl3 hu3
  let t : Vec := ![x/a 0,y/a 1,z/a 2]
  have ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1 := by
    intro i
    fin_cases i
    · exact ⟨x1,x2⟩
    · exact ⟨y1,y2⟩
    · exact ⟨z1,z2⟩
  refine ⟨⟨t,ht⟩,?_⟩
  intro i
  fin_cases i
  · change a 0*(x/a 0) + a 2*(1-z/a 2) ≤ L
    rw [x3,z4,add_comm]; exact s
  · change a 1*(y/a 1) + a 0*(1-x/a 0) ≤ L
    rw [y3,x4,add_comm]; exact q
  · change a 2*(z/a 2) + a 1*(1-y/a 1) ≤ L
    rw [z3,y4,add_comm]; exact r

end BlueSkies.Laws
